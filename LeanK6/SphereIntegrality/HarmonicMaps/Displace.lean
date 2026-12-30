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
public import LeanK6.SphereIntegrality.HarmonicMaps.Harmonic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The displacement bound

If the operators of a representation span all matrices, then the norms of
unit volume which are moved by a bounded distance by finitely many elements
form a bounded set. This reduces the input to the existence of equivariant
harmonic maps for isometric actions on the building whose displacement has
bounded sublevel sets. -/
noncomputable section
namespace HarmonicMaps
open Set Module
open LeanK6.PeriodMaps.Harmonic

section Displacement
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ} {W : Type} [AddCommGroup W]
  [Module K W]

/-- The norms with an orthogonal basis for which the reference basis has volume one. -/
def UnitVolume (b₀ : Basis (Fin n) K W) (N : W → ℝ) : Prop :=
  ∃ (b : Basis (Fin n) K W) (u : Fin n → ℝ), N = wnorm b u ∧ ‖b₀.det b‖ = Real.exp (∑ i, u i)

/-- If the image spans all endomorphisms, bounded displacement by a finite
set of group elements bounds the unit-volume norms relative to `b₀`. -/
theorem displacement (b₀ : Basis (Fin n) K W) {Γ : Type} [Group Γ] (ρ : Γ →* End K W)
    (span : Submodule.span K (range ρ) = ⊤) : ∃ S : Finset Γ, ∀ C : ℝ, ∃ R : ℝ, ∀ N, UnitVolume b₀ N →
      (∀ g ∈ S, ∀ v, N (ρ g v) ≤ Real.exp C*N v) → Near b₀ R N := by
  classical
  let E (x : Fin n × Fin n) : End K W := (b₀.coord x.2).smulRight (b₀ x.1)
  have mem (x) : ∃ c : Γ →₀ K, (c.sum fun g a => a • ρ g) = E x :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (span ▸ Submodule.mem_top)
  choose c hc using mem
  let S : Finset Γ := Finset.univ.biUnion fun x => (c x).support
  let D₀ : ℝ := (∑ x, ∑ g ∈ S, ‖c x g‖)+1
  have D₀1 : 1 ≤ D₀ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have coef (x) (g : Γ) (hg : g ∈ (c x).support) : ‖c x g‖ ≤ D₀ := by
    have m : g ∈ S := Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hg⟩
    have a := Finset.single_le_sum (f := fun g => ‖c x g‖) (fun g _ => norm_nonneg _) m
    have b := Finset.single_le_sum (f := fun x => ∑ g ∈ S, ‖c x g‖)
      (fun x _ => Finset.sum_nonneg fun g _ => norm_nonneg _) (Finset.mem_univ x)
    linarith
  refine ⟨S, fun C => ?_⟩
  let D : ℝ := D₀ * Real.exp (|C|)
  have D1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le D₀1 (Real.one_le_exp (abs_nonneg C))
  have D0 : 0 < D := by linarith
  refine ⟨Real.log (D*D), ?_⟩
  rintro _ ⟨b, u, rfl, vol⟩ move
  have star (i j : Fin n) (v : W) : ‖b₀.repr v j‖*wnorm b u (b₀ i) ≤ D*wnorm b u v := by
    have nn := wnorm_nonneg b u v
    have e : ∑ g ∈ (c (i, j)).support, c (i, j) g • ρ g v = b₀.repr v j • b₀ i := by
      have := LinearMap.congr_fun (hc (i, j)) v
      rw [Finsupp.sum, LinearMap.sum_apply] at this
      exact this
    rw [← wnorm_smul, ← e]
    refine wnorm_sum_le b u _ _ (mul_nonneg D0.le nn) fun g hg => ?_
    rw [wnorm_smul]
    have m : g ∈ S := Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hg⟩
    have a := (move g m v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self C)) nn)
    calc _ ≤ D₀*(Real.exp (|C|) * wnorm b u v) := mul_le_mul (coef _ g hg) a (wnorm_nonneg _ _ _) (by linarith)
      _ = _ := by simp only [D]; ring
  rw [Near, Real.exp_log (mul_pos D0 D0)]
  obtain rfl | n0 := Nat.eq_zero_or_pos n
  · intro v
    have z (b : Basis (Fin 0) K W) (u : Fin 0 → ℝ) : wnorm b u v = 0 := Real.iSup_of_isEmpty _
    rw [z, z, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  let o : Fin n := ⟨0, n0⟩
  set m := wnorm b u (b₀ o) with hm
  have m0 : 0 < m := wnorm_pos b u (b₀.ne_zero o)
  have up (i : Fin n) : wnorm b u (b₀ i) ≤ D*m := by
    have := star i o (b₀ o)
    rwa [Basis.repr_self, Finsupp.single_eq_same, norm_one, one_mul] at this
  have low (j : Fin n) (v : W) : ‖b₀.repr v j‖ ≤ D/m*wnorm b u v := by
    have := star o j v
    rw [div_mul_eq_mul_div, le_div_iff₀ m0]; exact this
  have ne : n ≠ 0 := n0.ne'
  have E0 := Real.exp_pos (∑ i, u i)
  -- the volume bounds the scale from both sides
  have b₁ : m ≤ D := by
    obtain ⟨π, h⟩ := det_le (b₀.toMatrix b)
    have h' : ‖b₀.det b‖ ≤ (D/m)^n*Real.exp (∑ i, u i) := by
      rw [Basis.det_apply]
      refine h.trans ((Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
        (low (π i) (b i)).trans_eq (by rw [wnorm_basis])).trans_eq ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Real.exp_sum]
    rw [vol] at h'
    have one : 1 ≤ (D/m)^n := le_of_mul_le_mul_right (by rwa [one_mul]) E0
    exact (one_le_div m0).mp ((one_le_pow_iff_of_nonneg (div_nonneg D0.le m0.le) ne).mp one)
  have b₂ : 1 ≤ D*m := by
    obtain ⟨π, h⟩ := det_le (b.toMatrix b₀)
    have inv : ‖(b.toMatrix b₀).det‖*Real.exp (∑ i, u i) = 1 := by
      rw [← vol, Basis.det_apply, ← norm_mul, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one,
        norm_one]
    have h' : ‖(b.toMatrix b₀).det‖ ≤ (D*m)^n*(Real.exp (∑ i, u i))⁻¹ := by
      refine h.trans ((Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_).trans_eq
        (b := ∏ i, D*m*Real.exp (-u (π i))) ?_)
      · have := (coord_le b u (b₀ i) (π i)).trans (up i)
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact this
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
          Equiv.sum_comp π fun i => -u i, Finset.sum_neg_distrib, Real.exp_neg]
    have one : 1 ≤ (D*m)^n := by
      have := mul_le_mul_of_nonneg_right h' E0.le
      rwa [inv, mul_assoc, inv_mul_cancel₀ E0.ne', mul_one] at this
    exact (one_le_pow_iff_of_nonneg (mul_nonneg D0.le m0.le) ne).mp one
  intro v
  constructor
  · have nn := wnorm_nonneg b₀ 0 v
    conv_lhs => rw [← b₀.sum_repr v]
    refine wnorm_sum_le b u _ _ (mul_nonneg (mul_pos D0 D0).le nn) fun i _ => ?_
    rw [wnorm_smul, mul_comm]
    have a : ‖b₀.repr v i‖ ≤ wnorm b₀ 0 v := by
      have := coord_le b₀ 0 v i
      rwa [Pi.zero_apply, Real.exp_zero, mul_one] at this
    exact mul_le_mul ((up i).trans (mul_le_mul_of_nonneg_left b₁ D0.le)) a (norm_nonneg _) (mul_pos D0 D0).le
  · have nn := wnorm_nonneg b u v
    refine wnorm_le _ _ (mul_nonneg (mul_pos D0 D0).le nn) fun i => ?_
    rw [Pi.zero_apply, Real.exp_zero, mul_one]
    refine (low i v).trans (mul_le_mul_of_nonneg_right ?_ nn)
    rw [div_le_iff₀ m0, mul_assoc]
    exact le_mul_of_one_le_right D0.le b₂
end Displacement

/-- A group acting properly and cocompactly on a Kähler manifold and by
isometries on the building of unit-volume norms over a local field,
with bounded sublevel sets of the displacement,
has an equivariant harmonic map to the building, with the regularity of
`HarmonicNorm`. -/
def BuildingMaps : Prop :=
  ∀ (Γ X : Type) [Group Γ] [MulAction Γ X] (A : Elliptic.ClosedHermitianForm Γ X)
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K]
    (n : ℕ) (ρ : Γ →* End K (Fin n → K)), (∀ g, ‖LinearMap.det (ρ g)‖ = 1) →
    (∃ S : Finset Γ, ∀ C : ℝ, ∃ R : ℝ, ∀ N, UnitVolume (Pi.basisFun K (Fin n)) N →
      (∀ g ∈ S, ∀ v, N (ρ g v) ≤ Real.exp C*N v) → Near (Pi.basisFun K (Fin n)) R N) →
    Nonempty (HarmonicNorm A n ρ)

end HarmonicMaps
