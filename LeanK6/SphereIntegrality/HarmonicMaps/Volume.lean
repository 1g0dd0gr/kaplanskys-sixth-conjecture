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

public import LeanK6.SphereIntegrality.HarmonicMaps.Blocks
public import LeanK6.SphereIntegrality.HarmonicMaps.Building

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The volumes of subspaces are convex functions on the space of norms

The logarithm of the volume of a split norm on a subspace is the logarithm of
the size of the wedge of a basis of the subspace (`lvol_restrict`). So it is
convex and Lipschitz on the space of split norms (`vol_conv`, `vol_lip`), and
the block volumes in `splitting` satisfy Jensen's inequality. -/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- A subspace has an orthogonal basis which extends to one of the space. -/
theorem extend_split : ∀ {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W] (b : Basis (Fin n) K W)
    (u : Fin n → ℝ) {k : ℕ} (F : Submodule K W) (_ : Basis (Fin k) K F),
    ∃ (y : Basis (Fin k) K F) (e : Basis (Fin n) K W) (w : Fin n → ℝ) (f : Fin k → Fin n),
      Function.Injective f ∧ wnorm b u = wnorm e w ∧ ∀ i, e (f i) = y i := by
  intro n
  induction n with
  | zero =>
    intro W _ _ b u k F β
    have : Subsingleton W := b.repr.toEquiv.subsingleton
    have : IsEmpty (Fin k) := ⟨fun i => β.ne_zero i (Subtype.ext (Subsingleton.elim _ _))⟩
    exact ⟨β, b, u, isEmptyElim, fun i => isEmptyElim i, rfl, fun i => isEmptyElim i⟩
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
      exact ⟨b.map Submodule.topEquiv.symm, b, u, id, Function.injective_id, rfl, fun i => rfl⟩
    · obtain ⟨ξ, ξ0, hξ⟩ := Submodule.exists_le_ker_of_lt_top F (lt_top_iff_ne_top.mpr top)
      obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (Fin (n+1)))
        (fun i => ‖ξ (b i)‖*Real.exp (-u i)) ⟨0, mem_univ _⟩
      have pj : 0 < ‖ξ (b j)‖*Real.exp (-u j) := by
        refine lt_of_le_of_ne (by positivity) fun z => ξ0 (b.ext fun i => ?_)
        have := hj i (mem_univ i)
        rw [← z] at this
        have := nonpos_of_mul_nonpos_left this (Real.exp_pos _)
        simpa using norm_le_zero_iff.mp this
      have ne : ξ (b j) ≠ 0 := fun z => by simp [z] at pj
      let t := (‖ξ (b j)‖*Real.exp (-u j))⁻¹
      have t0 : 0 < t := inv_pos.mpr pj
      have le (i) : ‖ξ (b i)‖*t ≤ Real.exp (u i) := by
        have := hj i (mem_univ i)
        rw [← div_eq_mul_inv, div_le_iff₀ pj]
        have e : ‖ξ (b i)‖ = Real.exp (u i)*(‖ξ (b i)‖*Real.exp (-u i)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        rw [e]
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      have te : t = ‖ξ (b j)‖⁻¹*Real.exp (u j) := by
        simp only [t, mul_inv, Real.exp_neg, inv_inv]
      obtain ⟨x, hx⟩ := cut b u ξ j t0 le (by
        rw [te, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ne), one_mul])
      let F' := F.comap (LinearMap.ker ξ).subtype
      let eF : F' ≃ₗ[K] F := Submodule.comapSubtypeEquivOfLe hξ
      obtain ⟨y, e, w, f, inj, h, hy⟩ := ih x (u ∘ j.succAbove) F' (β.map eF.symm)
      let v := (ξ (b j))⁻¹ • b j
      have hv : ξ v = 1 := by simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ ne]
      have nv : wnorm b u v = t := by rw [wnorm_smul, wnorm_basis, norm_inv, te]
      let e' : Basis (Fin (n+1)) K W := Basis.mkFinCons v e (fun c z hz h0 => by
          have := congrArg ξ h0
          rw [map_add, map_smul, hv, LinearMap.mem_ker.mp hz, map_zero, smul_eq_mul, mul_one, add_zero] at this
          exact this)
        fun z => ⟨-ξ z, by rw [LinearMap.mem_ker, map_add, map_smul, hv]; simp⟩
      have he : (e' : Fin (n+1) → W) = Fin.cons v ((↑) ∘ e) := Basis.coe_mkFinCons _ _ _ _
      have p := paste b u ξ v hv (fun i => by rw [nv]; exact le i) e w (fun z => (hx z).trans (congrFun h z)) e' he
      refine ⟨y.map eF, e', _, Fin.succ ∘ f, (Fin.succ_injective n).comp inj, p, fun i => ?_⟩
      rw [he]
      simp only [Function.comp_apply, Fin.cons_succ, hy]
      rfl

variable {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

theorem fam_change {k : ℕ} {F : Submodule K W} (y β : Basis (Fin k) K F) (b : Basis (Fin n) K W) (u : Fin n → ℝ) :
    fam b u (fun i => (β i : W)) = ‖y.det β‖*fam b u (fun i => (y i : W)) := by
  unfold fam
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  congr 1; funext f
  have : slice b (fun i => (β i : W)) f = slice b (fun i => (y i : W)) f*y.toMatrix β := by
    funext a c
    rw [Matrix.mul_apply]
    have h := congrArg (fun v : F => b.repr (v : W) (f a)) (y.sum_repr (β c))
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, SetLike.val_smul, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul] at h
    change b.repr (β c : W) (f a) = _
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [this, Matrix.det_mul, norm_mul, ← Basis.det_apply]
  ring

/-- The volume on a subspace is the size of the wedge of a basis. -/
theorem lvol_restrict {k : ℕ} {F : Submodule K W} (β : Basis (Fin k) K F) (b : Basis (Fin n) K W)
    (u : Fin n → ℝ) : 0 < fam b u (fun i => (β i : W)) ∧
      lvol β (fun v => wnorm b u v) = Real.log (fam b u fun i => (β i : W)) := by
  obtain ⟨y, e, w, f, inj, h, hy⟩ := extend_split b u F β
  have hy' : (fun i => (y i : W)) = e ∘ f := funext fun i => (hy i).symm
  have r : (fun v : F => wnorm b u v) = wnorm y (w ∘ f) := by
    refine wnorm_eq_of y (w ∘ f) fun c => ?_
    have : ((∑ i, c i • y i : F) : W) = ∑ i, c i • e (f i) := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hy]
    rw [this, h]
    refine le_antisymm (wnorm_sum_le e w _ _ (Real.iSup_nonneg fun _ => by positivity) fun i _ => ?_)
      (Real.iSup_le (fun i => ?_) (wnorm_nonneg _ _ _))
    · rw [wnorm_smul, wnorm_basis]
      exact le_ciSup (f := fun i => ‖c i‖*Real.exp ((w ∘ f) i)) (Set.finite_range _).bddAbove i
    · have q : e.repr (∑ i, c i • e (f i)) (f i) = c i := by
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply, sum_eq_single i]
        · simp
        · intro l _ hl
          simp [inj.ne hl]
        · simp
      have := coord_le e w (∑ i, c i • e (f i)) (f i)
      rwa [q] at this
  have t : fam b u (fun i => (y i : W)) = Real.exp (∑ i, w (f i)) := by
    rw [hy', fam_congr h, fam_basis e w inj]
  have d : 0 < ‖y.det β‖ := norm_pos_iff.mpr (det_ne _ _)
  have d' : ‖β.det y‖*‖y.det β‖ = 1 := by
    rw [← norm_mul, ← det_chain, Basis.det_self, norm_one]
  rw [fam_change y β, t]
  refine ⟨mul_pos d (Real.exp_pos _), ?_⟩
  rw [r, lvol_eq, Real.log_mul d.ne' (Real.exp_pos _).ne', Real.log_exp, eq_inv_of_mul_eq_one_left d', Real.log_inv]
  simp only [Function.comp_apply]
  ring

namespace Bld
variable {k : ℕ} {F : Submodule K W} (β : Basis (Fin k) K F)

/-- The volume on a subspace as a function on the space of norms. -/
def vol (x : Bld K W n) : ℝ := lvol β fun v => x.val v

theorem vol_pt (b : Basis (Fin n) K W) (u : Fin n → ℝ) :
    vol β (pt b u) = Real.log (fam b u fun i => (β i : W)) := (lvol_restrict β b u).2

theorem vol_convex (b : Basis (Fin n) K W) (u v : Fin n → ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    vol β (line b u v t) ≤ (1-t)*vol β (pt b u)+t*vol β (pt b v) := by
  rw [line, vol_pt, vol_pt, vol_pt]
  exact fam_convex b u v _ t0 t1 (lvol_restrict β b _).1 (lvol_restrict β b _).1 (lvol_restrict β b _).1

theorem vol_conv [ProperSpace K] : ConvFun (vol (n := n) β) := fun x y => by
  obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
  have h := vol_convex β b u v (t := 1/2) (by norm_num) (by norm_num)
  have e : line b u v (1/2) = pt b fun i => (u i+v i)/2 := by
    unfold line
    congr 1; funext i; ring
  rw [mid_pt, ← e]
  linarith

theorem vol_lip (x y : Bld K W n) : |vol β x-vol β y| ≤ k*dist x y := by
  have one (x y : Bld K W n) : vol β x-vol β y ≤ k*dist x y := by
    obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
    rw [vol_pt, vol_pt]
    obtain ⟨f, -, -, h⟩ := fam_move b v u _ (lvol_restrict β b u).1
    have h' : ∑ a, (u (f a)-v (f a)) ≤ ∑ _a : Fin k, dist (pt b u) (pt b v) := by
      refine sum_le_sum fun a _ => ?_
      rw [dist_comm, dist_pt]
      exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => (u i-v i)^2) (fun i _ => sq_nonneg _) (mem_univ (f a)))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
    linarith
  refine abs_le.mpr ⟨?_, one x y⟩
  have := one y x
  rw [dist_comm] at this
  linarith

theorem vol_cont : Continuous (vol (n := n) β) :=
  (LipschitzWith.of_dist_le_mul (K := k) fun x y => by rw [Real.dist_eq]; exact_mod_cast vol_lip β x y).continuous
end Bld
end HarmonicMaps
