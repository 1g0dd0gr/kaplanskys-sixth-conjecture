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

public import LeanK6.LinkInvariants.HeightIntervals.Reading
public import LeanK6.LinkInvariants.Embeddings.Embedding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable {p : MeshState C n}

def Transverse (p : MeshState C n) : Prop :=
  ∀ c t, LinearIndependent ℝ ![roundedDirection (p.1 c) t,roundedField (p.2 c) t]

theorem Transverse.ne (a : Transverse p) (c : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    blend (velocity (p.1 c) (k-1)) (velocity (p.1 c) k) t ≠ 0 := by
  rw [← (rounded_corner (p.1 c) (p.2 c) k ht).1]
  exact (a c _).ne_zero 0

theorem Transverse.edge (a : Transverse p) (c : C) (k : Fin n) : edgeVector (p.1 c) k ≠ 0 := by
  intro h
  exact a.ne c k (right_mem_Icc.mpr zero_le_one) (by rw [blend_one,velocity,h,smul_zero])

theorem Transverse.injective (a : Transverse p) (i : Vertex C n) :
    Function.Injective (point p.1 i) := by
  intro t u h
  have e : (t-u) • edgeVector (p.1 i.1) i.2 = point p.1 i t - point p.1 i u := by
    unfold edgeVector point blend
    module
  rw [h,sub_self] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (a.edge _ _))

theorem Transverse.next (a : Transverse p) (i : Vertex C n)
    (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) :
    point p.1 i t ≠ point p.1 (cycle C n i) u := by
  rintro e
  obtain ⟨c,k⟩ := i
  let r := 1 - t + u
  have hr : 0 < r := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) hu.1
  have hm : u / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 hr.le,
    (div_le_one hr).mpr (le_add_of_nonneg_left (sub_nonneg.mpr ht.2.le))⟩
  apply a.ne c (k+1) hm
  rw [add_sub_cancel_right]
  have q : r • blend (velocity (p.1 c) k) (velocity (p.1 c) (k+1)) (u/r) =
      (n : ℝ) • (point p.1 (cycle C n (c,k)) u - point p.1 (c,k) t) := by
    rw [blend,smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_div_cancel₀ u hr.ne']
    rw [show r - u = 1 - t by exact add_sub_cancel_right ..]
    simp only [velocity,edgeVector,point,cycle_apply,blend]
    module
  rw [e,sub_self,smul_zero] at q
  exact (smul_eq_zero.mp q).resolve_left hr.ne'

def Apart (B : C → Fin n → E3) (i j : Vertex C n) : Prop :=
  i ≠ j → cycle C n i ≠ j → cycle C n j ≠ i →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, point B i t ≠ point B j u

theorem from_apart (a : Transverse p) (b : ∀ i j, Apart p.1 i j) :
    Embedded (fun c => polygonFin (p.1 c)) := by
  intro c d s t e
  obtain ⟨i,r,hr,hs,es⟩ := split_parameter p.1 c s
  obtain ⟨j,u,hu,ht,et⟩ := split_parameter p.1 d t
  have eq := es.symm.trans (e.trans et)
  have ij : (c,i) = (d,j) := by
    by_contra h
    apply b _ _ h _ _ r (Ico_subset_Icc_self hr) u (Ico_subset_Icc_self hu) eq
    · intro g
      exact a.next _ hr hu (by rw [g]; exact eq)
    intro g
    exact a.next _ hu hr (by rw [g]; exact eq.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ij
  have := a.injective _ eq
  subst u
  refine ⟨rfl,⌊s⌋ - ⌊t⌋,?_⟩
  rw [Int.cast_sub]
  linarith only [hs,ht,Int.fract_add_floor s,Int.fract_add_floor t]

end LeanK6.Divisibility.Slabs
end

