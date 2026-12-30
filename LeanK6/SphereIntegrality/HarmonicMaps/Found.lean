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

public import LeanK6.SphereIntegrality.HarmonicMaps.Start
public import LeanK6.SphereIntegrality.HarmonicMaps.Realize
public import LeanK6.SphereIntegrality.HarmonicMaps.Gather
public import LeanK6.SphereIntegrality.HarmonicMaps.Displace

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Harmonic maps to the building -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open LeanK6.PeriodMaps.Harmonic

attribute [local instance] InnerProductSpace.complexToReal

section Action
variable {Γ : Type} [Group Γ] {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} {W : Type} [AddCommGroup W] [Module K W] (ρ : Γ →* End K W)

/-- The operator of an element of the group as an isomorphism. -/
def opr (g : Γ) : W ≃ₗ[K] W := LinearEquiv.ofLinear (ρ g) (ρ g⁻¹)
  (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl) (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

/-- The action on the building. -/
abbrev bact : MulAction Γ (Bld K W n) where
  smul g x := Bld.act (opr ρ g) x
  one_smul x := Subtype.ext (funext fun v => by
    change x.val (ρ 1⁻¹ v) = _
    rw [inv_one, map_one]; rfl)
  mul_smul g h x := Subtype.ext (funext fun v => by
    change x.val (ρ (g*h)⁻¹ v) = x.val (ρ h⁻¹ (ρ g⁻¹ v))
    rw [mul_inv_rev, map_mul]; rfl)

theorem bact_iso : letI := bact (n := n) ρ; IsIsometricSMul Γ (Bld K W n) :=
  letI := bact (n := n) ρ
  ⟨fun g => Isometry.of_dist_eq fun x y => Bld.dist_act (opr ρ g) x y⟩

theorem lvol_act (b₀ : Basis (Fin n) K W) {g : Γ} (hg : ‖LinearMap.det (ρ g)‖ = 1) (x : Bld K W n) : lvol b₀ (Bld.act (opr ρ g) x).val = lvol b₀ x.val := by
  obtain ⟨b, u, rfl⟩ := Bld.exists_pt x
  rw [Bld.act_pt, lvol_pt, lvol_pt]
  have e : b₀.det (b.map (opr ρ g)) = LinearMap.det (ρ g)*b₀.det b := by
    rw [← Basis.det_comp]; congr 1
  rw [e, norm_mul, hg, one_mul]

/-- The norms of volume one. -/
def unitBld (b₀ : Basis (Fin n) K W) : Set (Bld K W n) := {x | lvol b₀ x.val = 0}

theorem unit_closed (b₀ : Basis (Fin n) K W) : IsClosed (unitBld b₀) :=
  isClosed_eq (LipschitzWith.of_dist_le_mul (K := n) fun x y => by rw [Real.dist_eq]; exact_mod_cast lvol_lip b₀ x y).continuous continuous_const

theorem unit_conv [ProperSpace K] (b₀ : Basis (Fin n) K W) : Conv (unitBld b₀) := fun x hx y hy => by
  obtain ⟨b, u, v, rfl, rfl⟩ := Bld.exists_common x y
  simp only [unitBld, Set.mem_ofPred_eq, lvol_pt] at hx hy
  simp only [unitBld, Set.mem_ofPred_eq, Bld.mid_pt, lvol_pt]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

theorem unit_volume {b₀ : Basis (Fin n) K W} {x : Bld K W n} (hx : x ∈ unitBld b₀) : ∃ (b : Basis (Fin n) K W) (u : Fin n → ℝ), x.val = wnorm b u ∧ ‖b₀.det b‖ = Real.exp (∑ i, u i) := by
  obtain ⟨b, u, rfl⟩ := Bld.exists_pt x
  simp only [unitBld, Set.mem_ofPred_eq, lvol_pt] at hx
  exact ⟨b, u, rfl, by rw [sub_eq_zero.mp hx, Real.exp_log (norm_pos_iff.mpr (det_ne _ _))]⟩

theorem unit_base (b₀ : Basis (Fin n) K W) : Bld.pt b₀ 0 ∈ unitBld b₀ := by
  simp only [unitBld, Set.mem_ofPred_eq, lvol_pt, Basis.det_self, norm_one, Real.log_one, Pi.zero_apply, Finset.sum_const_zero, sub_zero]

theorem dist_of_near (b₀ : Basis (Fin n) K W) {x : Bld K W n} {R : ℝ} (h : Near b₀ R x.val) : dist x (Bld.pt b₀ 0) ≤ Real.sqrt (∑ _i : Fin n, R^2) := by
  obtain ⟨b, u, w, rfl, e⟩ := Bld.exists_common x (Bld.pt b₀ 0)
  have e' : wnorm b₀ 0 = wnorm b w := Bld.pt_eq.mp e
  rw [e, Bld.dist_pt]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨h₁, h₂⟩ := h (b i)
  change wnorm b u (b i) ≤ _ at h₁
  change _ ≤ _*wnorm b u (b i) at h₂
  rw [e', wnorm_basis, wnorm_basis, ← Real.exp_add, Real.exp_le_exp] at h₁ h₂
  exact sq_le_sq' (by linarith) (by linarith)
end Action

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  {n : ℕ} {W : Type} [AddCommGroup W] [Module K W] {ρ : Γ →* End K W}

/-- An equivariant map which is a limit of fixed points. -/
theorem exists_harmonic (s : A.Scale) [MeasurableSpace A.E] [BorelSpace A.E] (b₀ : Basis (Fin n) K W) (det : ∀ g, ‖LinearMap.det (ρ g)‖ = 1)
    (prop : ∃ S : Finset Γ, ∀ C : ℝ, ∃ R : ℝ, ∀ N, UnitVolume b₀ N → (∀ g ∈ S, ∀ v, N (ρ g v) ≤ Real.exp C*N v) → Near b₀ R N) :
    letI := bact (n := n) ρ
    ∃ (u₀ : X → Bld K W n) (U : ℝ → X → Bld K W n) (F : Filter ℝ) (u : X → Bld K W n), Cts s.net u₀ ∧ Lim s u₀ U F u ∧ ∀ x, u x ∈ unitBld b₀ := by
  let _ := bact (n := n) ρ
  have := bact_iso (n := n) ρ
  obtain ⟨u₀, cu, eu, mu, Λ, lu⟩ := exists_start s.net (Bld.pt b₀ 0) (unit_closed b₀) (unit_conv b₀)
    fun g => (lvol_act ρ b₀ (det g) _).trans (unit_base b₀)
  obtain ⟨S, hS⟩ := prop
  obtain ⟨U, F, u, L⟩ := exists_limit s cu eu lu (unit_closed b₀) (unit_conv b₀) mu S fun C => by
    obtain ⟨R, hR⟩ := hS C
    refine (isBounded_closedBall (x := Bld.pt b₀ 0) (r := Real.sqrt (∑ _i : Fin n, R^2))).subset fun y hy => mem_closedBall.mpr (dist_of_near b₀ (hR _ (unit_volume hy.1) fun g hg v => ?_))
    have h := Bld.val_le (g⁻¹ • y) y v
    have d : dist (g⁻¹ • y) y = dist (g • y) y := by rw [← dist_smul g (g⁻¹ • y) y, smul_inv_smul, dist_comm]
    have e : (g⁻¹ • y).val v = y.val (ρ g v) := by
      change y.val (ρ g⁻¹⁻¹ v) = _
      rw [inv_inv]
    rw [d, e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hy.2 g hg)) (by
      obtain ⟨b, w, e⟩ := y.2
      rw [e]; exact wnorm_nonneg _ _ _))
  exact ⟨u₀, U, F, u, cu, L, L.mem _ (unit_closed b₀) (unit_conv b₀) mu⟩

theorem equi_val {u : X → Bld K W n} (h : letI := bact (n := n) ρ; ∀ (g : Γ) x, u (g • x) = g • u x) (g : Γ) (x : X) (v : W) : (u (g • x)).val (ρ g v) = (u x).val v := by
  rw [h g x]
  change (u x).val (ρ g⁻¹ (ρ g v)) = _
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- **An equivariant harmonic map to the building.** -/
theorem exists_emap [MeasurableSpace A.E] [BorelSpace A.E] (b₀ : Basis (Fin n) K W) (det : ∀ g, ‖LinearMap.det (ρ g)‖ = 1)
    (prop : ∃ S : Finset Γ, ∀ C : ℝ, ∃ R : ℝ, ∀ N, UnitVolume b₀ N → (∀ g ∈ S, ∀ v, N (ρ g v) ≤ Real.exp C*N v) → Near b₀ R N) :
    Nonempty (EMap A n ρ) := by
  obtain ⟨s⟩ := A.exists_scale
  let _ := bact (n := n) ρ
  have := bact_iso (n := n) ρ
  obtain ⟨u₀, U, F, u, cu, L, mu⟩ := exists_harmonic s b₀ det prop
  refine ⟨⟨u, equi_val L.equi, b₀, mu, fun p => ?_, L.lip⟩⟩
  obtain ⟨S⟩ := L.spot p
  refine ⟨1, S.σ, S.om, S.ρ, S.v, one_pos, S.geo _, S.hmap cu _, fun x hx => ?_⟩
  have hx' : x ∈ ball (0 : A.E) (A.r p) := S.w.in_ball (by
    rw [mem_ball_zero_iff] at hx; linarith [S.hρ, S.w.r0, S.ρ0])
  rw [one_smul]
  refine ⟨hx', ?_, S.frame _ hx⟩
  change u (A.c p (HMap.retr S.ρ x)) = _
  rw [S.retr_ball hx]

/-- The representation of rank zero. -/
def HarmonicNorm.nil (A : ClosedHermitianForm Γ X) (ρ : Γ →* End K (Fin 0 → K)) : HarmonicNorm A 0 ρ where
  N _ := wnorm (Pi.basisFun K (Fin 0)) 0
  split _ := ⟨_, _, rfl⟩
  equivariant _ _ _ := congrArg _ (Subsingleton.elim _ _)
  lip q z hz := by
    obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    exact ⟨0, t, t0, ht, fun v hv => (hv (Subsingleton.elim _ _)).elim⟩
  sing := ∅
  closed := by let _ := A.top; exact isClosed_empty
  small q := by
    have e : {z | z ∈ ball (0 : A.E) (A.r q) ∧ A.c q z ∈ (∅ : Set X)} = ∅ := by ext; simp
    rw [e]; exact measure_empty
  frame _ _ _ _ := ⟨Pi.basisFun K (Fin 0), fun i => i.elim0, fun i => i.elim0, Eventually.of_forall fun _ => congrArg _ (Subsingleton.elim _ _)⟩

/-- The manifold is a point. -/
def HarmonicNorm.point [Subsingleton A.E] {u : X → Bld K W n} (equi : ∀ g x v, (u (g • x)).val (ρ g v) = (u x).val v) : HarmonicNorm A n ρ where
  N x := (u x).val
  split x := (u x).2
  equivariant := equi
  lip q z hz := by
    obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    refine ⟨0, t, t0, ht, fun v _ x _ y _ => ?_⟩
    rw [Subsingleton.elim x y, edist_self]; exact zero_le
  sing := ∅
  closed := by let _ := A.top; exact isClosed_empty
  small q := by
    have e : {z | z ∈ ball (0 : A.E) (A.r q) ∧ A.c q z ∈ (∅ : Set X)} = ∅ := by ext; simp
    rw [e]; exact measure_empty
  frame q z _ _ := by
    obtain ⟨b, w, h⟩ := (u (A.c q z)).2
    refine ⟨b, fun i _ => (w i : ℂ), fun i => Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun y => ?_⟩
    rw [Subsingleton.elim y z, h]
    simp only [Complex.ofReal_re]

/-- Existence of equivariant harmonic maps to buildings as specified in `BuildingMaps`. -/
theorem buildingMaps : BuildingMaps := by
  intro Γ X _ _ A K _ _ _ _ n ρ det prop
  let _ : MeasurableSpace A.E := borel A.E
  have : BorelSpace A.E := ⟨rfl⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · exact ⟨HarmonicNorm.nil A ρ⟩
  obtain ⟨U⟩ := exists_emap (A := A) (Pi.basisFun K (Fin n)) det prop
  rcases subsingleton_or_nontrivial A.E with h | h
  · exact ⟨HarmonicNorm.point U.equi⟩
  · exact ⟨U.harmonicNorm n0⟩

end HarmonicMaps
