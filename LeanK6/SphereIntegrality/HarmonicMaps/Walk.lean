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

public import LeanK6.SphereIntegrality.HarmonicMaps.Chart
public import LeanK6.SphereIntegrality.HarmonicMaps.Closed

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The steps of the kernel in the normal chart at a point -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

section Linear
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem det_bij {T : W →L[ℝ] W} (h : T.det ≠ 0) : Function.Bijective T := by
  have : IsUnit T.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact (Module.End.isUnit_iff _).mp this

theorem int_linear [MeasurableSpace W] [BorelSpace W] {T : W →L[ℝ] W} (h : 0 < T.det) (F : W → ℝ) : ∫ v, F v = ∫ ζ, F (T ζ)*T.det := by
  have b := det_bij h.ne'
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure W) MeasurableSet.univ (f := T) (f' := fun _ => T)
    (fun x _ => T.hasFDerivAt.hasFDerivWithinAt) b.1.injOn F
  rw [image_univ, b.2.range_eq, setIntegral_univ, setIntegral_univ] at this
  rw [this]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  rw [abs_of_pos h, smul_eq_mul, mul_comm]

theorem dens_smul {c : ℝ} (h : 0 < c) : ∃ κ : ℝ, 0 < κ ∧ ∀ A : W →L[ℝ] W, dens (c • A) = κ*dens A := by
  refine ⟨(√(c^finrank ℝ W))⁻¹, by positivity, fun A => ?_⟩
  have e : (c • A).det = c^finrank ℝ W*A.det := LinearMap.det_smul c A.toLinearMap
  rw [dens, dens, e, abs_mul, abs_of_pos (by positivity), Real.sqrt_mul (by positivity), mul_inv]
end Linear

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale) [MeasurableSpace A.E] [BorelSpace A.E]

/-- The local form of the kernel at a point, in the variable in which it is radial at width zero. -/
structure Walk (p : X) where
  r : ℝ
  h₀ : ℝ
  R : ℝ
  τ : A.E → A.E →L[ℝ] A.E
  g : ℝ × A.E × A.E → ℝ
  r0 : 0 < r
  h0 : 0 < h₀
  hR : 29 ≤ R
  r1 : r ≤ 1
  room : 2*r ≤ A.r p
  small : 2*(h₀*R) ≤ r
  sτ : ContDiffOn ℝ ∞ τ (ball 0 r)
  τ0 : τ 0 = 1
  sq : ∀ y ∈ ball (0 : A.E) r, τ y*τ y = cometric A p y
  sa : ∀ y ∈ ball (0 : A.E) r, ContinuousLinearMap.adjoint (τ y) = τ y
  near : ∀ y ∈ ball (0 : A.E) r, ‖τ y-1‖ ≤ 1/2
  det : ∀ y ∈ ball (0 : A.E) r, 0 < (τ y).det
  smooth : ContDiffOn ℝ ∞ g (Ioo (-h₀) h₀ ×ˢ ball 0 r ×ˢ univ)
  zero : ∀ h ∈ Ioo (-h₀) h₀, ∀ y ∈ ball (0 : A.E) r, ∀ ζ, R ≤ ‖ζ‖ → g (h, y, ζ) = 0
  nonneg : ∀ h ∈ Ioo (-h₀) h₀, ∀ y ∈ ball (0 : A.E) r, ∀ ζ, 0 ≤ g (h, y, ζ)
  centre : ∀ y ∈ ball (0 : A.E) r, ∀ ζ, g (0, y, ζ) = bell (‖ζ‖^2)
  eq : ∀ h, 0 < h → h < h₀ → ∀ y ∈ ball (0 : A.E) r, ∀ f, Cts s.net f →
    (heat s h).op (cur s) f (A.c p y) = h^finrank ℝ A.E*∫ ζ, g (h, y, ζ)*f (A.c p (y+h • τ y ζ))
  symm : ∀ h, 0 < h → h < h₀ → ∀ ρ, ρ+2*(h*R) < r → ∀ Q : A.E → A.E → ℝ, Continuous (fun x : A.E × A.E => Q x.1 x.2) →
    (∀ y y', y ∉ closedBall (0 : A.E) ρ → y' ∉ closedBall (0 : A.E) ρ → Q y y' = 0) →
    ∫ y in ball (0 : A.E) r, ∫ ζ, dens (cometric A p y)*g (h, y, ζ)*Q y (y+h • τ y ζ) =
      ∫ y in ball (0 : A.E) r, ∫ ζ, dens (cometric A p y)*g (h, y, ζ)*Q (y+h • τ y ζ) y

/-- The exchange of the two points in the chart. -/
theorem shear {p : X} {θ : A.E → ℝ} {T : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) (θ1 : θ = fun _ => 1) {r δ : ℝ} (δ0 : 0 < δ) (hδ : δ = s.δ p)
    (hr : r ≤ δ*a.r) (hr' : r ≤ A.r p) {h ρ : ℝ} (h0 : 0 < h) (hh : h < a.h₀) (hρ : ρ+h*δ*a.R < r) {Q : A.E → A.E → ℝ}
    (cQ : Continuous fun x : A.E × A.E => Q x.1 x.2)
    (off : ∀ y y', y ∉ closedBall (0 : A.E) ρ → y' ∉ closedBall (0 : A.E) ρ → Q y y' = 0) :
    ∫ y in ball (0 : A.E) r, ∫ v, dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q y (y+(h*δ) • v) =
      ∫ y in ball (0 : A.E) r, ∫ v, dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q (y+(h*δ) • v) y := by
  have hh' : h ∈ Ioo (-a.h₀) a.h₀ := ⟨by linarith, hh⟩
  have R0 := a.R0
  have m (y : A.E) (hy : y ∈ ball (0 : A.E) r) : δ⁻¹ • y ∈ ball (0 : A.E) a.r := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0, inv_mul_lt_iff₀ δ0]
    linarith
  -- the points which occur
  have near (y v : A.E) (hv : ‖v‖ < a.R) (o : y ∈ closedBall (0 : A.E) ρ ∨ y+(h*δ) • v ∈ closedBall (0 : A.E) ρ) : y ∈ closedBall (0 : A.E) (ρ+h*δ*a.R) := by
    have n : ‖(h*δ) • v‖ ≤ h*δ*a.R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr
    rw [mem_closedBall_zero_iff]
    rcases o with o | o
    · rw [mem_closedBall_zero_iff] at o
      linarith [(norm_nonneg _).trans n]
    · rw [mem_closedBall_zero_iff] at o
      have := norm_sub_le (y+(h*δ) • v) ((h*δ) • v)
      rw [add_sub_cancel_right] at this
      linarith
  have key {Q : A.E → A.E → ℝ} (cQ : Continuous fun x : A.E × A.E => Q x.1 x.2)
      (off : ∀ y y', y ∉ closedBall (0 : A.E) ρ → y' ∉ closedBall (0 : A.E) ρ → Q y y' = 0) :
      (∀ y ∉ ball (0 : A.E) r, ∀ v, dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q y (y+(h*δ) • v) = 0) ∧
      Integrable (fun x : A.E × A.E => dens (cometric A p x.1)*a.G (h, δ⁻¹ • x.1, x.2)*Q x.1 (x.1+(h*δ) • x.2)) (volume.prod volume) := by
    have z (y v : A.E) (h' : y ∉ closedBall (0 : A.E) (ρ+h*δ*a.R) ∨ a.R ≤ ‖v‖) : dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q y (y+(h*δ) • v) = 0 := by
      by_cases hv : a.R ≤ ‖v‖
      · rw [a.zero h _ v hv, mul_zero, zero_mul]
      · have h' := h'.resolve_right hv
        rw [off _ _ (fun hy => h' (near y v (not_le.mp hv) (.inl hy))) fun hy => h' (near y v (not_le.mp hv) (.inr hy)), mul_zero]
    have sub : closedBall (0 : A.E) (ρ+h*δ*a.R) ⊆ ball 0 r := closedBall_subset_ball hρ
    refine ⟨fun y hy v => z y v (.inl fun h => hy (sub h)), ?_⟩
    have c : ContinuousOn (fun x : A.E × A.E => dens (cometric A p x.1)*a.G (h, δ⁻¹ • x.1, x.2)*Q x.1 (x.1+(h*δ) • x.2))
        (closedBall 0 (ρ+h*δ*a.R) ×ˢ closedBall 0 a.R) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (cQ.comp (by fun_prop : Continuous fun x : A.E × A.E => (x.1, x.1+(h*δ) • x.2))).continuousOn
      · have : ContinuousOn (fun y => dens (cometric A p y)) (ball 0 r) := fun y hy => by
          have hy' := ball_subset_ball hr' hy
          exact (((dens_smooth (cometric_det A p hy')).comp y ((cometric_smooth A p).contDiffAt (isOpen_ball.mem_nhds hy'))).continuousAt).continuousWithinAt
        exact this.comp continuous_fst.continuousOn fun x hx => sub hx.1
      · exact a.smooth.continuousOn.comp (by fun_prop) fun x hx => ⟨hh', m _ (sub hx.1), mem_univ _⟩
    refine (c.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).integrable_of_forall_notMem_eq_zero fun x hx => z _ _ ?_
    rw [mem_prod, not_and_or] at hx
    refine hx.imp id fun h => ?_
    rw [mem_closedBall_zero_iff, not_le] at h
    exact h.le
  obtain ⟨z₁, i₁⟩ := key cQ off
  obtain ⟨z₂, i₂⟩ := key (Q := fun y y' => Q y' y) (cQ.comp continuous_swap) fun y y' h h' => off _ _ h' h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp only [z₁ y hy, integral_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp only [z₂ y hy, integral_zero]]
  have w₁ := integral_integral_swap (f := fun y v => dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q y (y+(h*δ) • v)) i₁
  have w₂ := integral_integral_swap (f := fun y v => dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q (y+(h*δ) • v) y) i₂
  rw [w₁, w₂, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun v => ?_)
  beta_reduce
  rw [← integral_add_right_eq_self _ ((h*δ) • v)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  have e : y+(h*δ) • v+(h*δ) • -v = y := by module
  rw [e]
  by_cases hv : a.R ≤ ‖v‖
  · rw [a.zero h _ v hv, a.zero h _ (-v) (by rwa [norm_neg])]; simp
  by_cases hQ : Q (y+(h*δ) • v) y = 0
  · rw [hQ, mul_zero, mul_zero]
  congr 1
  have o : y ∈ closedBall (0 : A.E) ρ ∨ y+(h*δ) • v ∈ closedBall (0 : A.E) ρ := by
    by_contra no
    rw [not_or] at no
    exact hQ (off _ _ no.2 no.1)
  have sub : closedBall (0 : A.E) (ρ+h*δ*a.R) ⊆ ball 0 r := closedBall_subset_ball hρ
  have y₁ := sub (near y v (not_le.mp hv) o)
  have y₂ := sub (near (y+(h*δ) • v) (-v) (by rw [norm_neg]; exact not_le.mp hv) (by rw [e]; exact o.symm))
  obtain ⟨κ, κ0, hκ⟩ := dens_smul (W := A.E) (inv_pos.mpr (pow_pos δ0 2))
  have d (y : A.E) : dens (s.metric p (δ⁻¹ • y)) = κ*dens (cometric A p y) := by
    rw [← hκ, ClosedHermitianForm.Scale.metric, ← hδ, smul_inv_smul₀ δ0.ne']; rfl
  have e' : δ⁻¹ • (y+(h*δ) • v) = δ⁻¹ • y+h • v := by
    rw [smul_add, smul_smul]; congr 2; field_simp
  have := a.symm h h0 hh _ (m y y₁) v (by rw [← e']; exact m _ y₂)
  rw [← e', d, d] at this
  refine mul_left_cancel₀ κ0.ne' ?_
  linarith

theorem exists_walk (p : X) : Nonempty (Walk s p) := by
  obtain ⟨a⟩ := exists_germ (s := s) p
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = s.δ p := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ s.pos p
  obtain ⟨r₁, τ, r₁0, hr₁, sτ, τ0, hτ⟩ := exists_root (A.pos p) (cometric_smooth A p) (cometric_zero A p) fun z hz => cometric_adjoint A p hz
  have aR := a.R0
  have ah := a.h0
  have ar := a.r0
  let r := min (min (δ*a.r) r₁) 2/2
  have r0 : 0 < r := by positivity
  let R := max (2*δ*a.R) 29
  have R0 : 0 < R := lt_max_of_lt_right (by norm_num)
  let h₀ := min a.h₀ (r/(2*R))
  have h₀0 : 0 < h₀ := by positivity
  have hr : r = min (min (δ*a.r) r₁) 2/2 := rfl
  have kr := min_le_left (min (δ*a.r) r₁) 2
  have k₁ : r ≤ δ*a.r := by linarith [min_le_left (δ*a.r) r₁]
  have k₂ : r ≤ r₁ := by linarith [min_le_right (δ*a.r) r₁]
  have m (y : A.E) (hy : y ∈ ball (0 : A.E) r) : δ⁻¹ • y ∈ ball (0 : A.E) a.r := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0, inv_mul_lt_iff₀ δ0]
    linarith
  have t (y : A.E) (hy : y ∈ ball (0 : A.E) r) := hτ y (ball_subset_ball k₂ hy)
  have ih : Ioo (-h₀) h₀ ⊆ Ioo (-a.h₀) a.h₀ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  let T (y : A.E) : A.E →L[ℝ] A.E := δ⁻¹ • τ y
  have dT (y : A.E) (hy : y ∈ ball (0 : A.E) r) : 0 < (T y).det := by
    have : (T y).det = δ⁻¹^finrank ℝ A.E*(τ y).det := LinearMap.det_smul δ⁻¹ (τ y).toLinearMap
    rw [this]
    have := (t y hy).2.2.2
    positivity
  have sT : ContDiffOn ℝ ∞ T (ball 0 r) := (sτ.mono (ball_subset_ball k₂)).const_smul _
  have mT (y : A.E) (hy : y ∈ ball (0 : A.E) r) : s.metric p (δ⁻¹ • y) = T y*T y := by
    rw [ClosedHermitianForm.Scale.metric, ← hδ, smul_inv_smul₀ δ0.ne']
    change (δ^2)⁻¹ • cometric A p y = _
    rw [← (t y hy).1]
    simp only [T]
    rw [smul_mul_smul_comm]
    congr 1; field_simp
  have move (y : A.E) (h : ℝ) (ζ : A.E) : (h*δ) • T y ζ = h • τ y ζ := by
    change (h*δ) • δ⁻¹ • τ y ζ = _
    rw [smul_smul]; congr 1; field_simp
  refine ⟨{ r := r, h₀ := h₀, R := R, τ := τ, g := fun x => a.G (x.1, δ⁻¹ • x.2.1, T x.2.1 x.2.2)*(T x.2.1).det
            r0 := r0, h0 := h₀0, hR := le_max_right _ _
            r1 := by linarith [min_le_right (min (δ*a.r) r₁) 2]
            room := by linarith [min_le_right (δ*a.r) r₁]
            small := ?_
            sτ := sτ.mono (ball_subset_ball k₂), τ0 := τ0, sq := fun y hy => (t y hy).1, sa := fun y hy => (t y hy).2.1
            near := fun y hy => (t y hy).2.2.1, det := fun y hy => (t y hy).2.2.2
            smooth := ?_, zero := ?_, nonneg := ?_, centre := ?_, eq := ?_, symm := ?_ }⟩
  · have : h₀*(2*R) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  · have sT' : ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => T x.2.1) (Ioo (-h₀) h₀ ×ˢ ball 0 r ×ˢ univ) :=
      sT.comp (by fun_prop) fun x hx => hx.2.1
    refine (a.smooth.comp (contDiff_fst.contDiffOn.prodMk (ContDiffOn.prodMk (by fun_prop) (sT'.clm_apply (by fun_prop)))) fun x hx => ?_).mul
      (det_smooth.comp_contDiffOn sT')
    exact ⟨ih hx.1, m _ hx.2.1, mem_univ _⟩
  · intro h _ y hy ζ hζ
    beta_reduce
    rw [a.zero, zero_mul]
    obtain ⟨-, T', nT', -, hT'⟩ := near_one (t y hy).2.2.1
    have n : ‖ζ‖ ≤ 2*‖τ y ζ‖ := by
      conv_lhs => rw [← hT' ζ]
      exact T'.le_of_opNorm_le nT' _
    change a.R ≤ ‖δ⁻¹ • τ y ζ‖
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0, le_inv_mul_iff₀ δ0]
    have := (le_max_left _ _).trans hζ
    linarith
  · intro h hh y hy ζ
    exact mul_nonneg (a.nonneg h (ih hh) _ (m y hy) _) (dT y hy).le
  · intro y hy ζ
    beta_reduce
    rw [a.centre _ (m y hy), one_mul, mT y hy, dens_sq (dT y hy), mul_assoc, inv_mul_cancel₀ (dT y hy).ne', mul_one]
    congr 1
    set w := Bm s p (δ⁻¹ • y) (T y ζ)
    have h4 : δ⁻¹ • y ∈ ball (0 : A.E) 4 := by
      refine ball_subset_ball ?_ (m y hy)
      have := mul_pos ah aR
      linarith [a.small]
    have e₁ : s.metric p (δ⁻¹ • y) w = T y ζ := Bm_right s p h4 _
    rw [mT y hy] at e₁
    have e₂ : T y w = ζ := (det_bij (dT y hy).ne').1 e₁
    have adj : ContinuousLinearMap.adjoint (T y) = T y := by
      simp only [T]
      rw [map_smul, (t y hy).2.1]
    have : ⟪w, T y ζ⟫ = ⟪T y w, ζ⟫ := by
      conv_lhs => rw [← adj]
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [this, e₂, real_inner_self_eq_norm_sq]
  · intro h h0 hh y hy f hf
    have e := a.eq h h0 (hh.trans_le (min_le_left _ _)) _ (m y hy) f hf
    have c (z : A.E) : Scl s p z = A.c p (δ • z) := by rw [Scl, hδ]
    simp only [c, smul_inv_smul₀ δ0.ne', smul_add, smul_smul] at e
    rw [e, int_linear (dT y hy)]
    congr 1
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [mul_comm δ h, move]; ring
  · intro h h0 hh ρ hρ Q cQ off
    have hR : 2*δ*a.R ≤ R := le_max_left _ _
    have := shear s a rfl δ0 hδ k₁ (k₂.trans hr₁) h0 (hh.trans_le (min_le_left _ _)) (ρ := ρ) (by nlinarith) cQ off
    have f (Q' : A.E → A.E → ℝ) : ∫ y in ball (0 : A.E) r, ∫ v, dens (cometric A p y)*a.G (h, δ⁻¹ • y, v)*Q' y (y+(h*δ) • v) =
        ∫ y in ball (0 : A.E) r, ∫ ζ, dens (cometric A p y)*(a.G (h, δ⁻¹ • y, T y ζ)*(T y).det)*Q' y (y+h • τ y ζ) := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      beta_reduce
      rw [int_linear (dT y hy)]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      beta_reduce
      rw [move]; ring
    have f' := f fun y y' => Q y' y
    rw [f Q, f'] at this
    exact this
end HarmonicMaps
