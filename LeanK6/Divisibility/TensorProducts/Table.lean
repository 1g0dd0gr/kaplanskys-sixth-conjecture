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

public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

/-!
# The double-index table for the exterior algebra

Work over an arbitrary field, with possibly different finite index types in
the two factors. The reverse comultiplication uses the original antipode
only when its square has been proved to be one.
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half Module
open scoped TensorProduct
set_option maxHeartbeats 900000
variable {K H G ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
  {t : Table ι} {u : Table κ}

def times (t : Table ι) (u : Table κ) : Table (ι × κ) where
  unitCoeff i := t.unitCoeff i.1 * u.unitCoeff i.2
  mulCoeff i j k := t.mulCoeff i.1 j.1 k.1 * u.mulCoeff i.2 j.2 k.2

def grid (x : Slot ι → K) (y : Slot κ → K) : Slot (ι × κ) → K
  | .inl (i,a,b) => comul x i.1 a.1 b.1 * comul y i.2 a.2 b.2
  | .inr (.inl i) => counit x i.1 * counit y i.2
  | .inr (.inr (i,a)) => antipode x i.1 a.1 * antipode y i.2 a.2

def cop (x : Slot ι → K) : Slot ι → K
  | .inl (i,a,b) => comul x i b a
  | .inr (.inl i) => counit x i
  | .inr (.inr (i,a)) => antipode x i a

theorem sum_prod (f : ι → K) (g : κ → K) :
    (∑ i, f i) * (∑ j, g j) = ∑ i : ι × κ, f i.1 * g i.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype ι] [Fintype κ] in
theorem indicator [DecidableEq ι] [DecidableEq κ] (i j : ι × κ) :
    ((if i = j then 1 else 0 : ℕ) : K) = ((if i.1 = j.1 then 1 else 0 : ℕ) : K) *
      ((if i.2 = j.2 then 1 else 0 : ℕ) : K) := by
  rcases i with ⟨a,b⟩; rcases j with ⟨c,e⟩
  by_cases h : a = c <;> simp [h]

set_option linter.unusedSimpArgs false in
theorem grid_valid [DecidableEq ι] [DecidableEq κ]
    {x : Slot ι → K} {y : Slot κ → K} (h : Valid t x) (k : Valid u y) :
    Valid (times t u) (grid x y) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  rcases k with ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b
    have eq := congrArg₂ (· * ·) (h1 a.1 b.1) (k1 a.2 b.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · ring
  · intro i j a b
    have eq := congrArg₂ (· * ·) (h2 i.1 j.1 a.1 b.1) (k2 i.2 j.2 a.2 b.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; ring
  · have eq := congrArg₂ (· * ·) (h3) (k3)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · ring
  · intro i j
    have eq := congrArg₂ (· * ·) (h4 i.1 j.1) (k4 i.2 j.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · ring
  · intro i a b c
    have eq := congrArg₂ (· * ·) (h5 i.1 a.1 b.1 c.1) (k5 i.2 a.2 b.2 c.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
  · intro i a
    have eq := congrArg₂ (· * ·) (h6 i.1 a.1) (k6 i.2 a.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · exact (indicator i a).symm
  · intro i a
    have eq := congrArg₂ (· * ·) (h7 i.1 a.1) (k7 i.2 a.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · exact (indicator i a).symm
  · intro i a
    have eq := congrArg₂ (· * ·) (h8 i.1 a.1) (k8 i.2 a.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · ring
  · intro i a
    have eq := congrArg₂ (· * ·) (h9 i.1 a.1) (k9 i.2 a.2)
    simp only [sum_prod,comul,counit,antipode] at eq
    simp only [times,comul,counit,antipode,grid,Nat.cast_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · ring

theorem times_fits [Ring H] [Ring G] [Algebra K H] [Algebra K G]
    (b : Basis ι K H) (c : Basis κ K G) (hb : Fits b t) (hc : Fits c u) :
    Fits (b.tensorProduct c) (times t u) := by
  constructor
  · rintro ⟨i,j⟩
    rw [Algebra.TensorProduct.one_def]
    simp only [Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply]
    rw [smul_eq_mul,mul_comm]
    exact (congrArg₂ (· * ·) (hb.1 i) (hc.1 j)).trans (Nat.cast_mul ..).symm
  · rintro ⟨i,a⟩ ⟨j,b'⟩ ⟨k,c'⟩
    simp only [Basis.tensorProduct_apply,Algebra.TensorProduct.tmul_mul_tmul,
      Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply]
    rw [smul_eq_mul,mul_comm]
    exact (congrArg₂ (· * ·) (hb.2 i j k) (hc.2 a b' c')).trans (Nat.cast_mul ..).symm

end LeanK6.TraceBounds.External
