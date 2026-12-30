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

public import LeanK6.LinkInvariants.RibbonTangles.Blocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The dual-label permutation and its action on the unit (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
namespace LinkedPair
open LeanK6.GroundField LeanK6.RegularTrace Module Matrix


variable {K J : Type} [Field K] [Ring J] [Algebra K J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)

theorem on_simple (i : Fin n) (x : J) (hx : ∀ y, Commute x y) :
    ∃ a : K, component e i x = a • 1 := by
  have h : component e i x ∈ Set.range (Matrix.scalar (Fin (d i))) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro r s _
    obtain ⟨y,hy⟩ := component_surj e i (Matrix.single r s 1)
    rw [← hy]
    exact (hx y).symm.map (component e i)
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm.trans (Algebra.algebraMap_eq_smul_one a)⟩

theorem central_test (i : Fin n) (x : J) :
    x * central e i = 0 ↔ component e i x = 0 := by
  constructor
  · intro h
    have hr := congrArg (component e i) h
    simpa only [map_mul,central_at,ite_true,mul_one,map_zero] using hr
  · intro h
    apply e.injective
    funext j
    change component e j (x * central e i) = component e j 0
    by_cases hi : i = j
    · subst j
      rw [map_mul,h,zero_mul,map_zero]
    rw [map_mul,central_at,ite_eq_right hi,mul_zero,map_zero]

variable [∀ i, NeZero (d i)]

theorem scalar_unique {i : Fin n} {a b : K}
    (h : a • (1 : Matrix (Fin (d i)) (Fin (d i)) K) = b • 1) : a = b := by
  simpa only [Matrix.smul_apply,Matrix.one_apply,ite_true,smul_eq_mul,mul_one]
    using congrArg (fun M => M 0 0) h

/-- The dual of a simple letter has action by the transpose of S. Thus
the unique central idempotent acting nontrivially on it specifies its
label. This characterization includes self-dual labels. -/
structure Anti (S : J →ₗ[K] J) : Prop where
  one : S 1 = 1
  mul : ∀ x y, S (x * y) = S y * S x
  invol : Function.Involutive S

variable {S : J →ₗ[K] J}

theorem dual_label (hs : Anti S) (i : Fin n) :
    ∃! j, component e i (S (central e j)) ≠ 0 := by
  have hex : ∃ j, component e i (S (central e j)) ≠ 0 := by
    by_contra! h
    have hz := congrArg (component e i) (congrArg S (central_sum e))
    simp only [map_sum,h,Finset.sum_const_zero,hs.one,map_one] at hz
    exact zero_ne_one hz
  obtain ⟨j,hj⟩ := hex
  have scalar (l : Fin n) : ∃ a : K, component e i (S (central e l)) = a • 1 := by
    apply on_simple
    intro x
    obtain ⟨y,rfl⟩ := hs.invol.surjective x
    have h := congrArg S (central_comm e l y).eq
    rw [hs.mul,hs.mul] at h
    exact h.symm
  refine ⟨j,hj,?_⟩
  intro k hk
  by_contra hne
  have h := congrArg (component e i) (congrArg S (central_mul e k j))
  rw [hs.mul,ite_eq_right hne,map_zero,map_zero,map_mul] at h
  obtain ⟨a,ha⟩ := scalar j
  obtain ⟨b,hb⟩ := scalar k
  rw [ha,hb,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at h
  have h' : a * b = 0 := scalar_unique (i := i) (h.trans (zero_smul K _).symm)
  rcases mul_eq_zero.mp h' with he | he
  · exact hj (ha.trans (by rw [he,zero_smul]))
  · exact hk (hb.trans (by rw [he,zero_smul]))

theorem duality (hs : Anti S) (χ : J →ₐ[K] K) (hχ : ∀ x, χ (S x) = χ x)
    {u : Fin n} (hu : ∀ x, component e u x = χ x • 1) :
    ∃ τ : Equiv.Perm (Fin n), τ u = u ∧
      ∀ i j, τ i = j ↔ component e i (S (central e j)) ≠ 0 := by
  have hsel (i : Fin n) : ∃ j, component e i (S (central e j)) ≠ 0 ∧
      ∀ k, component e i (S (central e k)) ≠ 0 → k = j := dual_label e hs i
  choose f hf huniq using hsel
  have hi (i : Fin n) : f (f i) = i := by
    symm
    apply huniq
    intro h
    have hz := (central_test e (f i) _).mpr h
    have he := congrArg S hz
    rw [hs.mul,hs.invol,map_zero] at he
    exact hf i ((central_test e i _).mp he)
  refine ⟨⟨f,f,hi,hi⟩,?_,fun i j => ⟨?_,fun h => (huniq i j h).symm⟩⟩
  · change f u = u
    symm
    apply huniq
    rw [hu,hχ,← hu,central_at,ite_eq_left rfl]
    exact one_ne_zero
  · intro h
    change f i = j at h
    subst j
    exact hf i

end LinkedPair
end LeanK6.Ribbon
