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

public import LeanK6.Moduli.RootStacks.Equations.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open LeanK6.PeriodMaps.Spheres
namespace Coarse

variable {i j k a b : Fin m} {q : Coarse T R} {u v w : R}


def num (q : Coarse T R) (i k j : Fin m) : R := (q.fraction i k j).1

def den (q : Coarse T R) (i k j : Fin m) : R := (q.fraction i k j).2

theorem num_map (f : R →+* S) (q : Coarse T R) (i k j : Fin m) :
    f (q.num i k j) = (q.push f).num i k j := congrArg Prod.fst (q.fraction_map f i k j)

theorem den_map (f : R →+* S) (q : Coarse T R) (i k j : Fin m) :
    f (q.den i k j) = (q.push f).den i k j := congrArg Prod.snd (q.fraction_map f i k j)

def Reads (q : Coarse T R) (i k j : Fin m) (u : R) : Prop :=
  q.num i k j = u * q.den i k j

namespace Reads

theorem map (h : q.Reads i k j u) (f : R →+* S) : (q.push f).Reads i k j (f u) := by
  rw [Reads,← num_map,← den_map,← map_mul,← h]

theorem unit (h : q.Reads i k j u) : IsUnit (q.den i k j) := by
  rcases q.fraction_unit i k j with t|t
  · exact (IsUnit.mul_iff.mp (show IsUnit (u * q.den i k j) from h ▸ t)).2
  exact t

theorem of_unit (h : IsUnit (q.den i k j)) : ∃ u : R, q.Reads i k j u :=
  ⟨q.num i k j * (↑h.unit⁻¹ : R),by rw [Reads,mul_assoc,h.val_inv_mul,mul_one]⟩

theorem unique (h : q.Reads i k j u) (g : q.Reads i k j v) : u = v :=
  h.unit.mul_left_inj.mp (h.symm.trans g)

theorem complex {q : Coarse T ℂ} {u : ℂ} :
    q.Reads i k j u ↔ k ∈ support q.curve.coords i j ∧ value (q.curve.coords i k j) = u := by
  constructor
  · intro h
    exact ⟨(q.fraction_finite _ _ _).mp h.unit,by
      rw [q.fraction_complex,quot_of_ne (show (q.fraction i k j).2 ≠ 0 from h.unit.ne_zero),value_coe]
      exact (div_eq_iff h.unit.ne_zero).mpr h⟩
  · rintro ⟨h,rfl⟩
    have e := ((q.fraction_finite _ _ _).mpr h).ne_zero
    rw [q.fraction_complex,quot_of_ne e,value_coe]
    exact (div_mul_cancel₀ _ e).symm


variable [Algebra ℂ R]

theorem of_common {U : Tree m} {p : Coarse U R} (h : q.Reads i k j u) (g : q.Common p) :
    p.Reads i k j u := by
  apply h.unit.mul_left_inj.mp
  have eq : q.num i k j * p.den i k j = p.num i k j * q.den i k j := g.cross i k j
  rw [← eq,h]; ring

theorem transfer (z : Test T) (h : ∀ x : Coarse T ℂ, x.Reads i k j (z.val x)) (q : Coarse T R) :
    q.Reads i k j (z.val q) := by
  obtain ⟨A,_,_,d,x,f,rfl⟩ := q.generic
  rw [← z.map]
  apply Reads.map
  apply d.equal
  intro g
  rw [num_map,map_mul,den_map,z.map]
  exact h _

theorem zero (q : Coarse T R) (i j : Fin m) : q.Reads i i j 0 := by
  refine transfer (i:=i) (j:=j) (k:=i) ⟨fun _ => 0,fun f _ => map_zero f⟩ ?_ q
  intro x
  apply complex.mpr
  obtain ⟨y,e⟩ := forget_surjective 1 x.curve
  rw [← e,coords_forget]
  exact screen_zero y i j

theorem one (q : Coarse T R) (h : i ≠ j) : q.Reads i j j 1 := by
  refine transfer (i:=i) (j:=j) (k:=j) 1 ?_ q
  intro x
  apply complex.mpr
  obtain ⟨y,e⟩ := forget_surjective 1 x.curve
  rw [← e,coords_forget]
  exact screen_one y h

theorem pos (q : Coarse T R) (U : T.Vertex) (hk : k ∈ U.val) :
    q.Reads (first U) k (second U) (q.point U k) := by
  let z : Test T := ⟨fun x => x.point U k,fun f x => x.point_map f U k⟩
  refine transfer (i:=first U) (j:=second U) (k:=k) z ?_ q
  intro x
  refine complex.mpr ⟨mem_support.mpr (locus_finite x.curve_mem (anchors U) hk),?_⟩
  change readPos x.curve U k = x.point U k
  rw [← recovered_expand x.curve_mem U hk,x.curve_recover,x.point_complex]

theorem slot (q : Coarse T R) (s : T.Free) :
    q.Reads (first s.1) s.2.val (second s.1) (q.shape s) := by
  let z : Test T := ⟨fun x => x.shape s,fun _ _ => rfl⟩
  refine transfer (i:=first s.1) (j:=second s.1) (k:=s.2.val) z ?_ q
  intro x
  refine complex.mpr ⟨mem_support.mpr (locus_finite x.curve_mem (anchors s.1) s.2.property.1.1),?_⟩
  exact congrFun (congrArg Prod.fst x.curve_recover) s

theorem axis_normal (q : Coarse T R) (V : T.Node) :
    q.Reads (axis V).i (axis V).j (axis V).k (q.normal V) := by
  let z : Test T := ⟨fun x => x.normal V,fun _ _ => rfl⟩
  refine transfer (i:=(axis V).i) (j:=(axis V).k) (k:=(axis V).j) z ?_ q
  intro x
  exact complex.mpr ⟨mem_support.mpr (locus_finite x.curve_mem (axis V).above
     ((T.parent_above V).1 (axis V).below.right)),x.curve_normal V⟩

end Reads
end Coarse

end LeanK6.Divisibility.RootAlgebra
end
