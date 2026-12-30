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

public import LeanK6.SphereIntegrality.HarmonicMaps.Minors
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Norms and direct sums

`lvol β N` is the logarithm of the volume of a split norm relative to a
reference basis. For a direct sum the sum of the volumes of the blocks is at
least the volume of the norm, with equality only if the norm is split by a
basis adapted to the direct sum. The difference bounds the error in the
comparison of the blocks of two norms with the two norms (`matched`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {W : Type*} [AddCommGroup W] [Module K W]

section Volume
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_ne (b y : Basis ι K W) : b.det y ≠ 0 := (b.isUnit_det y).ne_zero

theorem det_chain (a b y : Basis ι K W) : a.det y = a.det b*b.det y := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]

/-- A permutation compares the norms of the members of a basis with the
weights, with an error bounded by the defect of orthogonality. -/
theorem matched (b y : Basis ι K W) : ∃ π : Equiv.Perm ι, ∃ c : ι → ℝ, ∀ u : ι → ℝ,
    (∀ i, c i+u (π i) ≤ Real.log (wnorm b u (y i))) ∧
      ∑ i, (Real.log (wnorm b u (y i))-(c i+u (π i))) ≤
        ∑ i, Real.log (wnorm b u (y i))-(Real.log ‖b.det y‖+∑ i, u i) := by
  obtain ⟨π, hπ⟩ := det_le (b.toMatrix y)
  rw [← Basis.det_apply] at hπ
  have d0 : 0 < ‖b.det y‖ := norm_pos_iff.mpr (det_ne b y)
  have ne (i) : ‖b.toMatrix y (π i) i‖ ≠ 0 := fun z =>
    (d0.trans_le hπ).ne' (prod_eq_zero (mem_univ i) z)
  refine ⟨π, fun i => Real.log ‖b.toMatrix y (π i) i‖, fun u => ⟨fun i => ?_, ?_⟩⟩
  · have := coord_le b u (y i) (π i)
    rw [← Real.log_exp (u (π i)), ← Real.log_mul (ne i) (Real.exp_ne_zero _)]
    exact Real.log_le_log (mul_pos ((norm_nonneg _).lt_of_ne' (ne i)) (Real.exp_pos _)) this
  · rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp π u, ← Real.log_prod fun i _ => ne i]
    have := Real.log_le_log d0 hπ
    linarith

theorem hadamard (b y : Basis ι K W) (u : ι → ℝ) :
    Real.log ‖b.det y‖+∑ i, u i ≤ ∑ i, Real.log (wnorm b u (y i)) := by
  obtain ⟨π, c, h⟩ := matched b y
  have := (sum_nonneg fun i _ => sub_nonneg.mpr ((h u).1 i)).trans (h u).2
  linarith

theorem volume_unique (β b b' : Basis ι K W) (u u' : ι → ℝ) (h : wnorm b u = wnorm b' u') :
    ∑ i, u i-Real.log ‖β.det b‖ = ∑ i, u' i-Real.log ‖β.det b'‖ := by
  have h₁ := hadamard b b' u
  have h₂ := hadamard b' b u'
  rw [h] at h₁
  rw [← h] at h₂
  simp only [wnorm_basis, Real.log_exp] at h₁ h₂
  have one : Real.log ‖b.det b'‖+Real.log ‖b'.det b‖ = 0 := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr (det_ne _ _)) (norm_ne_zero_iff.mpr (det_ne _ _)),
      ← norm_mul, ← det_chain, Basis.det_self, norm_one, Real.log_one]
  have c₁ : Real.log ‖β.det b'‖ = Real.log ‖β.det b‖+Real.log ‖b.det b'‖ := by
    rw [det_chain β b b', norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (det_ne _ _)) (norm_ne_zero_iff.mpr (det_ne _ _))]
  linarith

open Classical in
/-- The logarithm of the volume of a split norm. -/
def lvol (β : Basis ι K W) (N : W → ℝ) : ℝ :=
  if h : ∃ (b : Basis ι K W) (u : ι → ℝ), N = wnorm b u then
    ∑ i, h.choose_spec.choose i-Real.log ‖β.det h.choose‖ else 0

theorem lvol_eq (β b : Basis ι K W) (u : ι → ℝ) :
    lvol β (wnorm b u) = ∑ i, u i-Real.log ‖β.det b‖ := by
  have h : ∃ (b' : Basis ι K W) (u' : ι → ℝ), wnorm b u = wnorm b' u' := ⟨b, u, rfl⟩
  rw [lvol, dite_eq_left h]
  exact (volume_unique β _ _ _ _ h.choose_spec.choose_spec).symm
end Volume

section Restrict

/-- The restriction of a split norm to a subspace is split. -/
theorem restrict_split : ∀ {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W] (b : Basis (Fin n) K W)
    (u : Fin n → ℝ) {k : ℕ} (F : Submodule K W) (_ : Basis (Fin k) K F),
    ∃ (y : Basis (Fin k) K F) (w : Fin k → ℝ), ∀ v : F, wnorm b u v = wnorm y w v := by
  intro n
  induction n with
  | zero =>
    intro W _ _ b u k F β
    have : Subsingleton W := b.repr.toEquiv.subsingleton
    refine ⟨β, 0, fun v => ?_⟩
    rw [Subsingleton.elim v 0, wnorm_zero, Submodule.coe_zero, wnorm_zero]
  | succ n ih =>
    intro W _ _ b u k F β
    have : FiniteDimensional K W := b.finiteDimensional_of_finite
    by_cases top : F = ⊤
    · subst top
      have e : k = n+1 := by
        have h₁ := finrank_eq_card_basis β
        have h₂ := finrank_eq_card_basis b
        rw [finrank_top] at h₁
        simpa [h₂] using h₁.symm
      subst e
      let y : Basis (Fin (n+1)) K (⊤ : Submodule K W) := b.map Submodule.topEquiv.symm
      refine ⟨y, u, fun v => ?_⟩
      simp only [wnorm, y, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
        Submodule.topEquiv_apply]
    · obtain ⟨ξ, ξ0, hξ⟩ := Submodule.exists_le_ker_of_lt_top F (lt_top_iff_ne_top.mpr top)
      obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (Fin (n+1)))
        (fun i => ‖ξ (b i)‖*Real.exp (-u i)) ⟨0, mem_univ _⟩
      have pj : 0 < ‖ξ (b j)‖*Real.exp (-u j) := by
        refine lt_of_le_of_ne (by positivity) fun z => ξ0 (b.ext fun i => ?_)
        have := hj i (mem_univ i)
        rw [← z] at this
        have := nonpos_of_mul_nonpos_left this (Real.exp_pos _)
        simpa using norm_le_zero_iff.mp this
      let t := (‖ξ (b j)‖*Real.exp (-u j))⁻¹
      have t0 : 0 < t := inv_pos.mpr pj
      obtain ⟨x, hx⟩ := cut b u ξ j t0 (fun i => by
        have := hj i (mem_univ i)
        rw [← div_eq_mul_inv, div_le_iff₀ pj]
        have e : ‖ξ (b i)‖ = Real.exp (u i)*(‖ξ (b i)‖*Real.exp (-u i)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        rw [e]
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le) (by
        have := norm_ne_zero_iff.mpr (fun z : ξ (b j) = 0 => by simp [z] at pj)
        simp only [t, mul_inv, Real.exp_neg, inv_inv]
        field_simp)
      let F' := F.comap (LinearMap.ker ξ).subtype
      let eF : F' ≃ₗ[K] F := Submodule.comapSubtypeEquivOfLe hξ
      obtain ⟨y, w, h⟩ := ih x (u ∘ j.succAbove) F' (β.map eF.symm)
      refine ⟨y.map eF, w, fun v => ?_⟩
      have h₁ := h (eF.symm v)
      have h₂ := hx (eF.symm v : F')
      have e : ((eF.symm v : LinearMap.ker ξ) : W) = v := rfl
      rw [e] at h₂
      rw [h₂, h₁]
      simp only [wnorm, Basis.map_repr, LinearEquiv.trans_apply]
end Restrict

section Sum
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}

theorem det_diagonal (M : ∀ a, Matrix (Fin (κ a)) (Fin (κ a)) K) :
    (Matrix.blockDiagonal' M).det = ∏ a, (M a).det := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := fun i j lt => by
    obtain ⟨a, i⟩ := i
    obtain ⟨a', i'⟩ := j
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt lt)
  rw [h.det_fintype]
  refine prod_congr rfl fun a _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype a).symm]
  congr 1
  ext i j
  exact Matrix.blockDiagonal'_apply_eq M a i j

/-- The determinant of an adapted basis is the product over the blocks. -/
theorem det_blocks (β y : ∀ a, Basis (Fin (κ a)) K (V a)) :
    (hV.collectedBasis β).det (hV.collectedBasis y) = ∏ a, (β a).det (y a) := by
  have : (hV.collectedBasis β).toMatrix (hV.collectedBasis y) =
      Matrix.blockDiagonal' fun a => (β a).toMatrix (y a) := by
    ext ⟨a, i⟩ ⟨a', i'⟩
    rw [Basis.toMatrix_apply]
    by_cases h : a = a'
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq, Basis.toMatrix_apply,
        hV.collectedBasis_repr_of_mem β (hV.collectedBasis_mem y ⟨a, i'⟩)]
      have : (⟨_, hV.collectedBasis_mem y ⟨a, i'⟩⟩ : V a) = y a i' :=
        Subtype.ext (congrFun (hV.collectedBasis_coe y) ⟨a, i'⟩)
      exact congrArg (fun v => (β a).repr v i) this
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hV.collectedBasis_repr_of_mem_ne β (Ne.symm h) (hV.collectedBasis_mem y ⟨a', i'⟩)
  rw [Basis.det_apply, this, det_diagonal]
  simp only [Basis.det_apply]

/-- The volume of the restriction to a block. -/
def bvol (β : ∀ a, Basis (Fin (κ a)) K (V a)) (N : W → ℝ) (a : ι) : ℝ := lvol (β a) fun v => N v

/-- The defect of orthogonality of a direct sum. -/
def defect (β : ∀ a, Basis (Fin (κ a)) K (V a)) (N : W → ℝ) : ℝ :=
  ∑ a, bvol β N a-lvol (hV.collectedBasis β) N

theorem defect_eq (β y : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u : (Σ a, Fin (κ a)) → ℝ) (w : ∀ a, Fin (κ a) → ℝ)
    (h : ∀ a (v : V a), wnorm b u v = wnorm (y a) (w a) v) :
    defect hV β (wnorm b u) = ∑ i, Real.log (wnorm b u (hV.collectedBasis y i))-
      (Real.log ‖b.det (hV.collectedBasis y)‖+∑ i, u i) := by
  have e₁ (a) : bvol β (wnorm b u) a = ∑ i, w a i-Real.log ‖(β a).det (y a)‖ := by
    rw [bvol, show (fun v : V a => wnorm b u v) = wnorm (y a) (w a) from funext (h a), lvol_eq]
  have e₂ (i : Σ a, Fin (κ a)) : Real.log (wnorm b u (hV.collectedBasis y i)) = w i.1 i.2 := by
    rw [hV.collectedBasis_coe, h, wnorm_basis, Real.log_exp]
  have e₃ : Real.log ‖(hV.collectedBasis β).det (hV.collectedBasis y)‖ =
      ∑ a, Real.log ‖(β a).det (y a)‖ := by
    rw [det_blocks, norm_prod, Real.log_prod fun a _ => norm_ne_zero_iff.mpr (det_ne _ _)]
  have e₄ : Real.log ‖(hV.collectedBasis β).det (hV.collectedBasis y)‖ =
      Real.log ‖(hV.collectedBasis β).det b‖+Real.log ‖b.det (hV.collectedBasis y)‖ := by
    rw [det_chain _ b, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (det_ne _ _)) (norm_ne_zero_iff.mpr (det_ne _ _))]
  simp only [defect, e₁, lvol_eq, e₂, sum_sub_distrib, ← e₃, e₄, Fintype.sum_sigma]
  ring

variable {n : ℕ}

theorem blocks_split (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u : (Σ a, Fin (κ a)) → ℝ) : ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : ∀ a, Fin (κ a) → ℝ),
      ∀ a (v : V a), wnorm b u v = wnorm (y a) (w a) v := by
  let e := Fintype.equivFin (Σ a, Fin (κ a))
  have h (v : W) : wnorm b u v = wnorm (b.reindex e) (u ∘ e.symm) v := by
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply]
    exact (e.symm.iSup_comp (g := fun i => ‖b.repr v i‖*Real.exp (u i))).symm
  choose y w hy using fun a => restrict_split (b.reindex e) (u ∘ e.symm) (V a) (β a)
  exact ⟨y, w, fun a v => (h v).trans (hy a v)⟩

theorem defect_nonneg (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u : (Σ a, Fin (κ a)) → ℝ) : 0 ≤ defect hV β (wnorm b u) := by
  obtain ⟨y, w, h⟩ := blocks_split β b u
  rw [defect_eq hV β y b u w h]
  exact sub_nonneg.mpr (hadamard _ _ _)

/-- The norm is at most the orthogonal sum of its blocks. -/
theorem le_blocks (b y : Basis ι K W) (u : ι → ℝ) (v : W) :
    wnorm b u v ≤ wnorm y (fun i => Real.log (wnorm b u (y i))) v := by
  conv_lhs => rw [← y.sum_repr v]
  refine wnorm_sum_le b u _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
  rw [wnorm_smul]
  have := coord_le y (fun i => Real.log (wnorm b u (y i))) v i
  rwa [Real.exp_log (wnorm_pos b u (y.ne_zero i))] at this

/-- A norm without defect is split by an adapted basis. -/
theorem split_of_defect (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Σ a, Fin (κ a)) K W)
    (u : (Σ a, Fin (κ a)) → ℝ) (h : defect hV β (wnorm b u) = 0) :
    ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ),
      wnorm b u = wnorm (hV.collectedBasis y) w := by
  obtain ⟨y, w, hy⟩ := blocks_split β b u
  rw [defect_eq hV β y b u w hy] at h
  let Y := hV.collectedBasis y
  let t (i) := Real.log (wnorm b u (Y i))
  refine ⟨y, t, ?_⟩
  change wnorm b u = wnorm Y t
  let e := Fintype.equivFin (Σ a, Fin (κ a))
  have re (b : Basis (Σ a, Fin (κ a)) K W) (u : (Σ a, Fin (κ a)) → ℝ) :
      wnorm b u = wnorm (b.reindex e) (u ∘ e.symm) := by
    funext v
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply]
    exact (e.symm.iSup_comp (g := fun i => ‖b.repr v i‖*Real.exp (u i))).symm
  obtain ⟨c, s, s', h₁, h₂⟩ := common (b.reindex e) (Y.reindex e) (u ∘ e.symm) (t ∘ e.symm)
  rw [← re] at h₁ h₂
  have le (i) : s i ≤ s' i := by
    have := le_blocks b Y u (c i)
    change _ ≤ wnorm Y t _ at this
    rwa [h₁, h₂, wnorm_basis, wnorm_basis, Real.exp_le_exp] at this
  let c' := c.reindex e.symm
  have back (s : Fin (Fintype.card (Σ a, Fin (κ a))) → ℝ) : wnorm c s = wnorm c' (s ∘ e) := by
    rw [re c' (s ∘ e)]
    congr 1
    · ext i; simp [c']
    · ext i; simp
  have v₁ := volume_unique b b c' u (s ∘ e) (h₁.trans (back s))
  have v₂ := volume_unique b Y c' t (s' ∘ e) (h₂.trans (back s'))
  rw [Basis.det_self, norm_one, Real.log_one] at v₁
  have eq : ∑ i, s i = ∑ i, s' i := by
    have e₁ : ∑ i, (s ∘ e) i = ∑ i, s i := e.sum_comp s
    have e₂ : ∑ i, (s' ∘ e) i = ∑ i, s' i := e.sum_comp s'
    have h' : ∑ i, t i-(Real.log ‖b.det Y‖+∑ i, u i) = 0 := h
    linarith
  have : s = s' := funext fun i =>
    (sum_eq_sum_iff_of_le fun i _ => le i).mp eq i (mem_univ i)
  rw [h₁, h₂, this]
end Sum
end HarmonicMaps
