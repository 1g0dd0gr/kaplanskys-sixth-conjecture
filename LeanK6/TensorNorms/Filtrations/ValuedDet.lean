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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Determinant valuations associated with additive norms

For a frame e orthonormal for s, the value attached to a reference basis b
is the valuation of the determinant of its columns in e. This file proves
the coordinate estimates, basis independence, and compatible-reference
rules. No completeness assumption is used once the frames have been chosen.
-/

noncomputable section
namespace LeanK6.Flag

open Matrix Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (w : AddValuation K (WithTop ℝ))

section Determinant

theorem value_prod {J : Type*} (s : Finset J) (f : J → K) :
    w (∏ j ∈ s, f j) = ∑ j ∈ s, w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.map_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, w.map_mul, ih]

variable [Fintype ι] [DecidableEq ι]

/-- Columnwise determinant estimate, valid also for a singular matrix. -/
theorem det_lower (A : Matrix ι ι K) (r : ι → ℝ)
    (h : ∀ i j, (r j : WithTop ℝ) ≤ w (A i j)) :
    ((∑ j, r j : ℝ) : WithTop ℝ) ≤ w A.det := by
  rw [Matrix.det_apply', WithTop.coe_sum]
  apply Finset.sum_induction _ (fun x => (∑ j, (r j : WithTop ℝ)) ≤ w x)
  · intro a b ha hb
    exact (le_min ha hb).trans (w.map_add a b)
  · rw [w.map_zero]; exact le_top
  · intro σ _
    have hσ : w (↑(Equiv.Perm.sign σ : ℤ) : K) = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
        rw [he] <;> simp [w.map_neg, w.map_one]
    rw [w.map_mul, hσ, zero_add, value_prod]
    exact Finset.sum_le_sum fun j _ => h (σ j) j

/-- Determinant change from basis e to basis b, with the columns of b
written in e. The value is finite since the matrix is invertible. -/
def detChange (e b : Basis ι K V) : ℝ :=
  (w (e.det b)).untopD 0

theorem detChange_coe (e b : Basis ι K V) :
    (detChange w e b : WithTop ℝ) = w (e.det b) := by
  have h := w.ne_top_iff.mpr (e.isUnit_det b).ne_zero
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp h
  rw [detChange, ← hz, WithTop.untopD_coe]

theorem detChange_add (a b c : Basis ι K V) :
    detChange w a b + detChange w b c = detChange w a c := by
  apply WithTop.coe_eq_coe.mp
  rw [WithTop.coe_add, detChange_coe, detChange_coe, detChange_coe,
    ← w.map_mul, Basis.det_mul_det]

theorem detChange_self (a : Basis ι K V) :
    detChange w a a = 0 := by
  apply WithTop.coe_eq_coe.mp
  rw [detChange_coe, Basis.det_self, w.map_one, WithTop.coe_zero]

theorem detChange_lower (e b : Basis ι K V) (r : ι → ℝ)
    (hc : ∀ i j, (r j : WithTop ℝ) ≤ w (e.repr (b j) i)) :
    (∑ j, r j) ≤ detChange w e b := by
  apply WithTop.coe_le_coe.mp
  rw [detChange_coe,Basis.det_apply]
  exact det_lower w _ r hc

/-- The usual sign convention: the value of a reference determinant
increases when its basis columns have larger norm values. -/
theorem detChange_of_bounds (e b : Basis ι K V) (c : ℝ)
    (hc : ∀ i j, (c : WithTop ℝ) ≤ w (e.repr (b j) i)) :
    (Fintype.card ι : ℝ) * c ≤ detChange w e b := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    detChange_lower w e b (fun _ => c) hc

theorem detChange_nonneg (e b : Basis ι K V)
    (hc : ∀ i j, 0 ≤ w (e.repr (b j) i)) : 0 ≤ detChange w e b := by
  simpa using detChange_of_bounds w e b 0 hc

/-- The reference basis is immaterial for the determinant difference. -/
theorem detChange_diff (a b ref : Basis ι K V) :
    detChange w a ref - detChange w b ref = detChange w a b := by
  rw [← detChange_add w a b ref,add_sub_cancel_right]

theorem detChange_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e b : Basis ι K V)
    (σ : ι ≃ κ) :
    detChange w (e.reindex σ) (b.reindex σ) = detChange w e b := by
  unfold detChange
  rw [Basis.det_reindex']
  simp [Function.comp_def]

end Determinant


section ExactSequence
variable {W κ : Type*} [AddCommGroup W] [Module K W]
variable {p : V →ₗ[K] W} {g h : W →ₗ[K] V}

/-- A section identifies V with ker p × W. No norm condition is used
in computing the determinant of the resulting basis. -/
def splitEquiv (p : V →ₗ[K] W) (g : W →ₗ[K] V) (hg : ∀ y, p (g y) = y) :
    (LinearMap.ker p × W) ≃ₗ[K] V where
  toLinearMap := (LinearMap.ker p).subtype.coprod g
  invFun x := (⟨x - g (p x), LinearMap.mem_ker.mpr (by rw [map_sub,hg,sub_self])⟩,p x)
  left_inv := by
    rintro ⟨x,y⟩
    have hx : p x = 0 := x.property
    apply Prod.ext
    · apply Subtype.ext
      change (x : V) + g y - g (p ((x : V) + g y)) = x
      rw [map_add, hx, zero_add, hg, add_sub_cancel_right]
    · change p ((x : V) + g y) = y
      rw [map_add,hx,zero_add,hg]
  right_inv := by
    intro x
    exact sub_add_cancel x (g (p x))

def splitBasis (a : Basis ι K (LinearMap.ker p)) (b : Basis κ K W)
    (g : W →ₗ[K] V) (hg : ∀ y, p (g y) = y) : Basis (ι ⊕ κ) K V :=
  (a.prod b).map (splitEquiv p g hg)

theorem splitBasis_inl (a : Basis ι K (LinearMap.ker p)) (b : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (j : ι) :
    splitBasis a b g hg (.inl j) = a j := by
  rw [splitBasis,Basis.map_apply,Basis.prod_apply]
  change (a j : V) + g 0 = _
  rw [map_zero,add_zero]

theorem splitBasis_inr (a : Basis ι K (LinearMap.ker p)) (b : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (j : κ) :
    splitBasis a b g hg (.inr j) = g (b j) := by
  rw [splitBasis,Basis.map_apply,Basis.prod_apply]
  change (0 : V) + g (b j) = _
  rw [zero_add]

theorem splitBasis_repr_inr (a : Basis ι K (LinearMap.ker p)) (b : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (x : V) (j : κ) :
    (splitBasis a b g hg).repr x (.inr j) = b.repr (p x) j := by
  rw [splitBasis,Basis.map_repr,LinearEquiv.trans_apply,Basis.prod_repr_inr]
  rfl

theorem splitBasis_repr_inl (a : Basis ι K (LinearMap.ker p)) (b : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (x : LinearMap.ker p) (j : ι) :
    (splitBasis a b g hg).repr x (.inl j) = a.repr x j := by
  have hx : (splitEquiv p g hg).symm x = (x,0) := by
    rw [LinearEquiv.symm_apply_eq]
    change (x : V) = (x : V) + g 0
    rw [map_zero,add_zero]
  rw [splitBasis,Basis.map_repr,LinearEquiv.trans_apply,hx,Basis.prod_repr_inl]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The change-of-basis matrix has its two usual diagonal blocks and
lower-left zero. The two sections need not coincide. -/
theorem splitBasis_det (a a' : Basis ι K (LinearMap.ker p)) (b b' : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (hh : ∀ y, p (h y) = y) :
    (splitBasis a b g hg).det (splitBasis a' b' h hh) = a.det a' * b.det b' := by
  let M := (splitBasis a b g hg).toMatrix (splitBasis a' b' h hh)
  have he : M = Matrix.fromBlocks (a.toMatrix a') M.toBlocks₁₂ 0 (b.toMatrix b') := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp only [M, Basis.toMatrix_apply,splitBasis_inl,splitBasis_repr_inl,
        Matrix.fromBlocks_apply₁₁]
    · rfl
    · have hz : p (a' j) = 0 := (a' j).property
      simp only [M,Basis.toMatrix_apply,splitBasis_inl,splitBasis_repr_inr,hz,
        map_zero,zero_apply, Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
    · simp only [M,Basis.toMatrix_apply,splitBasis_inr,splitBasis_repr_inr,hh,
        Matrix.fromBlocks_apply₂₂]
  rw [Basis.det_apply]
  change M.det = _
  rw [he,Matrix.det_fromBlocks_zero₂₁,Basis.det_apply,Basis.det_apply]

/-- Additivity of determinant differences in an exact sequence. -/
theorem detChange_split (a a' : Basis ι K (LinearMap.ker p)) (b b' : Basis κ K W)
    (hg : ∀ y, p (g y) = y) (hh : ∀ y, p (h y) = y) :
    detChange w (splitBasis a b g hg) (splitBasis a' b' h hh) =
      detChange w a a' + detChange w b b' := by
  apply WithTop.coe_eq_coe.mp
  rw [WithTop.coe_add, detChange_coe,detChange_coe,detChange_coe,splitBasis_det,w.map_mul]

end ExactSequence

end LeanK6.Flag

namespace LeanK6.Flag

open Module LeanK6.Orthogonal

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)}
variable {s t : V → WithTop ℝ} {q r : W → WithTop ℝ}

theorem onb_value {a : Basis ι K V} (ha : IsONB w s a) (j : ι) :
    s (a j) = 0 := by
  classical
  apply le_antisymm
  · have hj := (ha (a j) _).mp le_rfl j
    simpa only [Basis.repr_self_apply, ite_true, w.map_one] using hj
  · apply (ha (a j) _).mpr
    intro i
    rw [Basis.repr_self_apply]
    split
    · rw [w.map_one]
    · rw [w.map_zero]; exact le_top

theorem onb_reindex {a : Basis ι K V} (ha : IsONB w s a) (e : ι ≃ κ) :
    IsONB w s (a.reindex e) := by
  intro x c
  rw [ha]
  simp only [Basis.repr_reindex_apply]
  exact (Equiv.forall_congr_right e.symm).symm

/-- Combining an orthonormal frame on the kernel with an orthonormal
quotient frame, lifted by an isometric section, is orthonormal. -/
theorem onb_split {p : V →ₗ[K] W} {g : W →ₗ[K] V}
    {a : Basis ι K (LinearMap.ker p)} {b : Basis κ K W}
    (hs : IsNorm w s) (hq : IsQuotient p s q)
    (ha : IsONB w (fun z : LinearMap.ker p => s z) a) (hb : IsONB w q b)
    (hg : ∀ y, p (g y) = y) (hg' : ∀ y, s (g y) = q y) :
    IsONB w s (splitBasis a b g hg) := by
  intro z c
  obtain ⟨⟨x,y⟩,rfl⟩ := (splitEquiv p g hg).surjective z
  rw [splitBasis,Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change c ≤ s ((x : V) + g y) ↔ _
  rw [hq.orthogonal hs hg hg', le_min_iff,ha x,hb y]
  simp only [Sum.forall, Basis.prod_repr_inl,Basis.prod_repr_inr]

section Values
variable [Fintype ι] [DecidableEq ι] {a b : Basis ι K V}

/-- A basis orthonormal for the other norm gives a lower bound for
the determinant difference by testing its individual columns. -/
theorem onb_test (ha : IsONB w s a) (b : Basis ι K V)
    (f : ι → ℝ) (hf : ∀ j, (f j : WithTop ℝ) ≤ s (b j)) :
    (∑ j, f j) ≤ detChange w a b :=
  detChange_lower w a b f fun i j => (ha _ _).mp (hf j) i

theorem onb_order (ha : IsONB w s a) (hb : IsONB w t b) (h : ∀ x, t x ≤ s x) :
    0 ≤ detChange w a b := by
  apply detChange_nonneg
  intro i j
  apply (ha _ _).mp _ i
  exact (onb_value hb j).symm.le.trans (h _)

theorem onb_det_zero (ha : IsONB w s a) (hb : IsONB w s b) :
    detChange w a b = 0 := by
  have h := detChange_add w a b a
  rw [detChange_self] at h
  linarith only [h,onb_order ha hb (fun _ => le_rfl),onb_order hb ha (fun _ => le_rfl)]
end Values

variable [FiniteDimensional K V]

/-- The reference value is determined by an orthonormal frame whenever one exists. -/
def volume (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) : ℝ := by
  classical
  exact if h : ∃ b : Basis (Fin (finrank K V)) K V, IsONB w s b then
    detChange w h.choose (finBasis K V) else 0

theorem volume_onb {a : Basis (Fin (finrank K V)) K V} (ha : IsONB w s a) :
    volume w s = detChange w a (finBasis K V) := by
  have hex : ∃ b : Basis (Fin (finrank K V)) K V, IsONB w s b := ⟨a,ha⟩
  rw [volume,dite_eq_left hex,← detChange_add w hex.choose a (finBasis K V),
    onb_det_zero hex.choose_spec ha, zero_add]

theorem volume_diff [Fintype ι] [DecidableEq ι] {a b : Basis ι K V}
    (ha : IsONB w s a) (hb : IsONB w t b) :
    volume w s - volume w t = detChange w a b := by
  let e := a.indexEquiv (finBasis K V)
  rw [volume_onb (onb_reindex ha e),volume_onb (onb_reindex hb e),
      detChange_diff,detChange_reindex]

end LeanK6.Flag
