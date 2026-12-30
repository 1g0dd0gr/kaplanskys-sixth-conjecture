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

public import LeanK6.Algebra.Antipode.AntipodeCoproduct
public import LeanK6.Algebra.GroundField
public import Mathlib.Data.Matrix.Basis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The unit label and central idempotents of a split algebra (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
namespace LinkedPair
open LeanK6.GroundField LeanK6.RegularTrace Module Matrix


variable {K J : Type} [Field K] [Ring J] [Algebra K J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)

def component (i : Fin n) : J →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K :=
  (Pi.evalAlgHom K _ i).comp e.toAlgHom

theorem component_apply (i : Fin n) (x : J) : component e i x = e x i := rfl

theorem component_surj (i : Fin n) : Function.Surjective (component e i) := by
  intro X
  exact ⟨e.symm (Pi.single i X),by simp [component_apply]⟩

/-- A block idempotent, used both for isolating the counit block and for
computing the permutation induced by duality. -/
def central (i : Fin n) : J := e.symm (Pi.single i 1)

theorem central_at (i j : Fin n) :
    component e j (central e i) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [central,component_apply]
  simp [central,component_apply,h,Ne.symm h]

theorem central_sum : (∑ i, central e i) = 1 := by
  apply e.injective
  funext j
  change component e j (∑ i, central e i) = component e j 1
  simp [map_sum,central_at]

theorem central_comm (i : Fin n) (x : J) : Commute (central e i) x := by
  apply e.injective
  funext j
  change component e j (central e i * x) = component e j (x * central e i)
  rw [map_mul,map_mul,central_at]
  split <;> simp

theorem central_mul (i j : Fin n) :
    central e i * central e j = if i = j then central e i else 0 := by
  apply e.injective
  funext l
  change component e l (central e i * central e j) = component e l _
  rw [map_mul,central_at,central_at]
  by_cases h : i = j
  · subst j
    by_cases hi : i = l <;> simp [central_at,hi]
  by_cases hi : i = l
  · subst l
    simp [h,Ne.symm h]
  simp [h,hi]

private theorem diag_total :
    (∑ i, ∑ a : Fin (d i), splitBasis e ⟨i,a,a⟩) = 1 := by
  apply e.injective
  funext j
  ext u v
  simp only [map_sum,map_one,Pi.one_apply,Finset.sum_apply,Matrix.sum_apply,readBasis,Matrix.one_apply]
  rw [Fintype.sum_eq_single j]
  · by_cases h : u = v
    · subst v
      simp
    rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = u
    · subst a
      simp [h]
    simp [ha]
  · intro i hi
    simp [hi]

private theorem at_block (i : Fin n) (a c : Fin (d i)) :
    component e i (splitBasis e ⟨i,a,c⟩) = Matrix.single a c 1 := by
  ext r s
  simp [component_apply,readBasis,Matrix.single]

private theorem diagonal_sandwich (i : Fin n) (a : Fin (d i)) (x : J) :
    splitBasis e ⟨i,a,a⟩ * x * splitBasis e ⟨i,a,a⟩ =
      component e i x a a • splitBasis e ⟨i,a,a⟩ := by
  apply e.injective
  funext j
  change component e j (_ * x * _) = component e j (_ • _)
  rw [map_mul,map_mul,map_smul]
  by_cases h : i = j
  · subst j
    rw [at_block,Matrix.single_mul_mul_single,one_mul,mul_one]
    ext r s
    simp [Matrix.single]
  have hz : component e j (splitBasis e ⟨i,a,a⟩) = 0 := by
    ext r s
    simp [component_apply,readBasis,h]
  rw [hz,Matrix.zero_mul,Matrix.zero_mul,smul_zero]

theorem unit_block (χ : J →ₐ[K] K) :
    ∃ i, d i = 1 ∧ ∀ x, component e i x = χ x • 1 := by
  obtain ⟨i,a,ha⟩ : ∃ i, ∃ a : Fin (d i), χ (splitBasis e ⟨i,a,a⟩) ≠ 0 := by
    by_contra! h
    have h' := congrArg χ (diag_total e)
    simp only [map_sum,h,Finset.sum_const_zero,map_one] at h'
    exact zero_ne_one h'
  have hc : χ (splitBasis e ⟨i,a,a⟩) = 1 := by
    have h := congrArg χ (diagonal_sandwich e i a 1)
    simp only [map_mul,map_one,Matrix.one_apply,ite_true,mul_one,one_smul] at h
    exact mul_left_cancel₀ ha (h.trans (mul_one _).symm)
  have he (x : J) : χ x = component e i x a a := by
    have h := congrArg χ (diagonal_sandwich e i a x)
    simpa only [map_mul,hc,one_mul,mul_one,map_smul,smul_eq_mul] using h
  have hall (s : Fin (d i)) : s = a := by
    by_contra h
    have h' := map_mul χ (splitBasis e ⟨i,a,s⟩) (splitBasis e ⟨i,s,a⟩)
    rw [he,he,he,map_mul,at_block,at_block] at h'
    simp [Matrix.mul_apply,Matrix.single,h] at h'
  refine ⟨i,by rw [← Fintype.card_fin (d i)]; exact Fintype.card_eq_one_iff.mpr ⟨a,hall⟩,?_⟩
  intro x
  ext r s
  rw [hall r,hall s,he]
  simp

end LinkedPair
end LeanK6.Ribbon
