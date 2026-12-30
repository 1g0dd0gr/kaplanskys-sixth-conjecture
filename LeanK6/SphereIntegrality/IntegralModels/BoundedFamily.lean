/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology

set_option autoImplicit false
set_option maxHeartbeats 650000

structure Detector (K R : Type*) [NormedField K] [CommRing R] [Algebra K R] where
  v : MulRingSeminorm R
  ev : R →ₐ[K] K
  le : ∀ r, ‖ev r‖ ≤ v r

namespace Detector
variable {K R α : Type*} [NormedField K] [CommRing R] [Algebra K R]
  (D : Detector K R) (l : Filter α)

def bounded : Subalgebra K (K × (α → R)) where
  carrier := {x | Tendsto (fun i => D.ev (x.2 i)) l (𝓝 x.1) ∧
    ∃ C : ℝ, ∀ᶠ i in l, D.v (x.2 i) ≤ C}
  zero_mem' := by
    refine ⟨?_,0,Eventually.of_forall fun _ => ?_⟩
    · simpa using (tendsto_const_nhds (x := (0 : K)) (f := l))
    · simp
  one_mem' := by
    refine ⟨?_,1,Eventually.of_forall fun _ => ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : K)) (f := l))
    · simp
  add_mem' := by
    rintro x y ⟨hx,c,hc⟩ ⟨hy,d,hd⟩
    refine ⟨by simpa using hx.add hy,c+d,?_⟩
    filter_upwards [hc,hd] with i hi hj
    exact (map_add_le_add D.v _ _).trans (add_le_add hi hj)
  mul_mem' := by
    rintro x y ⟨hx,c,hc⟩ ⟨hy,d,hd⟩
    refine ⟨by simpa using hx.mul hy,c*d,?_⟩
    filter_upwards [hc,hd] with i hi hj
    change D.v (x.2 i * y.2 i) ≤ c*d
    rw [map_mul]
    exact mul_le_mul hi hj (apply_nonneg _ _) ((apply_nonneg _ _).trans hi)
  algebraMap_mem' k := by
    refine ⟨?_, D.v (algebraMap K R k), Eventually.of_forall fun i => le_rfl⟩
    simpa using (tendsto_const_nhds (x := k) (f := l))

def first : D.bounded l →ₐ[K] K :=
  (AlgHom.fst K K (α → R)).comp (D.bounded l).val

def atIndex (i : α) : D.bounded l →ₐ[K] R where
  toFun x := x.val.2 i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def null : Ideal (D.bounded l) where
  carrier := {x | D.first l x = 0 ∧ Tendsto (fun i => D.v (D.atIndex l i x)) l (𝓝 0)}
  zero_mem' := by simp; exact tendsto_const_nhds
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨by rw [map_add,hx,hy,add_zero], ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h.add k) (fun i => apply_nonneg _ _) (fun i => ?_)
    rw [map_add]
    exact map_add_le_add D.v _ _
  smul_mem' r x hx := by
    obtain ⟨e,t⟩ := hx
    obtain ⟨C,hC⟩ := r.property.2
    refine ⟨by rw [smul_eq_mul,map_mul,e,mul_zero],?_⟩
    have u : Tendsto (fun i => C * D.v (D.atIndex l i x)) l (𝓝 0) := by
      simpa using t.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun i => apply_nonneg _ _) ?_
    filter_upwards [hC] with i hi
    rw [smul_eq_mul,map_mul,map_mul]
    exact mul_le_mul_of_nonneg_right hi (apply_nonneg _ _)

abbrev RingAt := D.bounded l ⧸ D.null l

def cls : D.bounded l →ₐ[K] D.RingAt l := Ideal.Quotient.mkₐ K _

def aug : D.RingAt l →ₐ[K] K :=
  Ideal.Quotient.liftₐ (D.null l) (D.first l) fun _ h => h.1

@[simp] theorem aug_cls (x : D.bounded l) : D.aug l (D.cls l x) = D.first l x := rfl

theorem cls_eq (x y : D.bounded l) (h : D.first l x = D.first l y)
    (v : Tendsto (fun i => D.v (D.atIndex l i x - D.atIndex l i y)) l (𝓝 0)) :
    D.cls l x = D.cls l y := by
  apply Ideal.Quotient.eq.mpr
  change D.first l (x-y) = 0 ∧ Tendsto (fun i => D.v (D.atIndex l i (x-y))) l (𝓝 0)
  exact ⟨by rw [map_sub,h,sub_self], by simpa only [map_sub]⟩

theorem cancel {d : D.RingAt l} (hd : D.aug l d = 1) (x : D.bounded l)
    (hx : d * D.cls l x = 0) : Tendsto (fun i => D.v (D.atIndex l i x)) l (𝓝 0) := by
  obtain ⟨b,rfl⟩ := (show Function.Surjective (D.cls l) from
    Ideal.Quotient.mkₐ_surjective K _) d
  rw [← map_mul] at hx
  have h : b*x ∈ D.null l := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have t : Tendsto (fun i => D.v (D.atIndex l i (b*x))) l (𝓝 0) := h.2
  have w : Tendsto (fun i => ‖D.ev (D.atIndex l i b)‖) l (𝓝 1) := by
    have p : Tendsto (fun i => D.ev (D.atIndex l i b)) l (𝓝 (D.aug l (D.cls l b))) := b.property.1
    simpa [hd] using p.norm
  have z : Tendsto (fun i => 2 * D.v (D.atIndex l i (b*x))) l (𝓝 0) := by
    simpa using t.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => apply_nonneg _ _) ?_
  filter_upwards [w.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num)] with i hi
  rw [map_mul,map_mul,← mul_assoc]
  exact le_mul_of_one_le_left (apply_nonneg _ _)
    (by linarith [(hi.trans (D.le _))])

end Detector
end SphereIntegrality
end
