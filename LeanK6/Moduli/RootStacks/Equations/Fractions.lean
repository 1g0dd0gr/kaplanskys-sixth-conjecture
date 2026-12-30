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

public import LeanK6.Moduli.RootStacks.Equations.Realize
public import LeanK6.Moduli.RootStacks.Equations.Specialize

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

def point (q : Coarse T R) (U : T.Vertex) (i : Fin m) : R :=
  spread q.shape (lengths q.shape q.normal) U i

theorem point_map (φ : R →+* S) (q : Coarse T R) (U : T.Vertex) (i : Fin m) :
    φ (q.point U i) = (q.push φ).point U i := by
  rw [point,spread_map,lengths_map]; rfl

theorem point_unit (q : Coarse T R) {U : T.Vertex} {i j : Fin m} (f : T.Fork U.val i j) :
    IsUnit (q.point U j - q.point U i) :=
  (unit_discriminant _ _).mp q.admissible U j i f.symm

theorem point_complex (q : Coarse T ℂ) (U : T.Vertex) (i : Fin m) :
    q.point U i = Tree.expand q.chartData U i := spread_complex _ _ _ _

def fraction (q : Coarse T R) (i k j : Fin m) : R × R :=
  if h : i = j then (0,1) else
    let U := (T.common h k).choose
    (q.point U k - q.point U i, q.point U j - q.point U i)

theorem fraction_map (φ : R →+* S) (q : Coarse T R) (i k j : Fin m) :
    Prod.map φ φ (q.fraction i k j) = (q.push φ).fraction i k j := by
  unfold fraction
  split <;> simp only [Prod.map_apply,map_sub,point_map,map_zero,map_one]

theorem fraction_unit (q : Coarse T R) (i k j : Fin m) :
    IsUnit (q.fraction i k j).1 ∨ IsUnit (q.fraction i k j).2 := by
  unfold fraction
  split
  next => exact .inr isUnit_one
  next h =>
    rcases (T.common h k).choose_spec with ⟨f,_⟩|⟨f,_⟩
    · exact .inr (q.point_unit (U := (T.common h k).choose) f)
    · exact .inl (q.point_unit (U := (T.common h k).choose) f)

theorem fraction_complex (q : Coarse T ℂ) (i k j : Fin m) :
    q.curve.coords i k j = quot (q.fraction i k j).1 (q.fraction i k j).2 := by
  rw [curve,plumb_eq q.chart_mem]
  change (Tree.smooth q.chart_mem).coord i k j = _
  unfold fraction
  split
  next h => subst j; rw [coord_diag,quot_of_ne one_ne_zero,zero_div]
  next h =>
    simp only [point_complex]
    rcases (T.common h k).choose_spec with ⟨f,hk⟩|⟨f,hj⟩
    · exact frac_in q.chart_mem (U := (T.common h k).choose) f hk
    · exact frac_out q.chart_mem (U := (T.common h k).choose) f hj h

theorem fraction_finite (q : Coarse T ℂ) (i k j : Fin m) :
    IsUnit (q.fraction i k j).2 ↔ k ∈ support q.curve.coords i j := by
  rw [isUnit_iff_ne_zero,mem_support,q.fraction_complex,quot]
  split <;> simp_all

def denominatorTest (T : Tree m) (i k j : Fin m) : Test T where
  val q := (q.fraction i k j).2
  map f q := congrArg Prod.snd (fraction_map f q i k j)

end Coarse

abbrev Conditions (U : Tree m) :=
  {a : Fin m × Fin m × Fin m // a.1 ≠ a.2.2 ∧ a.2.1 ∈ U.join a.1 a.2.2}

def overlap (T U : Tree m) : Test T where
  val q := ∏ a : Conditions U, (q.fraction a.val.1 a.val.2.1 a.val.2.2).2
  map f q := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun a _ => congrArg Prod.snd (q.fraction_map f _ _ _)

variable {U : Tree m}

theorem overlap_iff {q : Coarse T R} :
    (overlap T U).Open q ↔ ∀ i j : Fin m, i ≠ j → ∀ k ∈ U.join i j,
      IsUnit (q.fraction i k j).2 := by
  unfold Test.Open overlap
  simp only [IsUnit.prod_iff,Finset.mem_univ,forall_true_left]
  exact ⟨fun h i j e k a => h ⟨(i,k,j),e,a⟩,fun h a => h _ _ a.property.1 _ a.property.2⟩

theorem overlap_complex {q : Coarse T ℂ} :
    (overlap T U).Open q ↔ q.curve ∈ U.locus := by
  rw [overlap_iff]
  simp only [Coarse.fraction_finite]
  exact ⟨fun h i j e k a => h i j e k a,fun h i j e _ a => h i j e a⟩

end LeanK6.Divisibility.RootAlgebra
end
