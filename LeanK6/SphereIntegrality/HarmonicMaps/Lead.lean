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

public import LeanK6.SphereIntegrality.HarmonicMaps.Hold
public import LeanK6.SphereIntegrality.HarmonicMaps.Couple

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The first two moments of a coupled step -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped RealInnerProductSpace

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The second moment of the cutoff is a trace. -/
theorem bell_trace {m : ℝ} (hm : ∀ a c : W, ∫ ζ, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    (β : W →L[ℝ] W →L[ℝ] ℝ) : ∫ ζ, bell (‖ζ‖^2)*β ζ ζ = m*∑ k, β (b k) (b k) := by
  classical
  have e (ζ : W) : bell (‖ζ‖^2)*β ζ ζ = ∑ k, ∑ j, β (b k) (b j)*(bell (‖ζ‖^2)*(⟪ζ, b k⟫*⟪ζ, b j⟫)) := by
    have x : β ζ ζ = ∑ k, ∑ j, ⟪ζ, b k⟫*(⟪ζ, b j⟫*β (b k) (b j)) := by
      have r := b.sum_repr' ζ
      conv_lhs => rw [← r]
      have t (v : W) : β (∑ k, ⟪b k, ζ⟫ • b k) v = ∑ k, ⟪b k, ζ⟫*β (b k) v := by
        change β.flip v _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; rfl
      rw [t]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      rw [real_inner_comm, real_inner_comm (b j)]
      simp only [smul_eq_mul]
    rw [x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have i (k j : ι) : Integrable fun ζ : W => β (b k) (b j)*(bell (‖ζ‖^2)*(⟪ζ, b k⟫*⟪ζ, b j⟫)) :=
    (bell_int (u := fun ζ => ⟪ζ, b k⟫*⟪ζ, b j⟫) (by fun_prop)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => i k j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => i k j]
  simp only [integral_const_mul, hm, b.inner_eq_ite]
  simp [mul_comm]

/-- Bilinear forms are bounded. -/
theorem bil_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) : ∃ N, 0 ≤ N ∧ ∀ v w, |B v w| ≤ N*‖v‖*‖w‖ :=
  ⟨|‖B‖|, abs_nonneg _, fun v w => (B.le_opNorm₂ v w).trans (by gcongr; exact le_abs_self _)⟩

/-- The pair of two linear maps. -/
def prL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S T : E →L[ℝ] E) : E →L[ℝ] WithLp 2 (E × E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm : (E × E) →L[ℝ] WithLp 2 (E × E)).comp (S.prod T)

theorem pr_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) : ‖pr a b‖ ≤ ‖a‖+‖b‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [pr_sq, one_pr, two_pr]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- A coupling of two densities along an isometry, with a bound of a second moment. -/
theorem couple_two {m : ℝ} (hm : ∀ a c : W, ∫ ζ : W, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    {R κ : ℝ} (hR : 29 ≤ R) (κ0 : 0 ≤ κ) {q q' : W → ℝ} (d₁ : Dens R q) (d₂ : Dens R q')
    (h₁ : ∀ ζ, |q ζ-bell (‖ζ‖^2)/(∫ ζ : W, bell (‖ζ‖^2))| ≤ κ) (h₂ : ∀ ζ, |q' ζ-bell (‖ζ‖^2)/(∫ ζ : W, bell (‖ζ‖^2))| ≤ κ)
    {S₁ S₂ : W →L[ℝ] W} (n₁ : ‖S₁‖ ≤ 2) (n₂ : ‖S₂‖ ≤ 2) (P : W ≃ₗᵢ[ℝ] W) :
    ∃ π : Measure (W × W), IsProbabilityMeasure π ∧ π.map Prod.fst = dense q ∧ π.map Prod.snd = dense q' ∧
        (∀ᵐ x ∂π, ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R) ∧ ∀ (B : WithLp 2 (W × W) →L[ℝ] WithLp 2 (W × W) →L[ℝ] ℝ) (N : ℝ), 0 ≤ N → (∀ v, |B v v| ≤ N*‖v‖^2) →
          ∫ x, B (pr (S₁ x.1) (S₂ x.2)) (pr (S₁ x.1) (S₂ x.2)) ∂π ≤
            (∫ ζ : W, bell (‖ζ‖^2))⁻¹*(m*∑ k, B (pr (S₁ (b k)) (S₂ (P (b k)))) (pr (S₁ (b k)) (S₂ (P (b k)))))+
              2*(κ*(4*R)^2*volume.real (closedBall (0 : W) R))*N := by
  have m0 := bell_mass W
  set m₀ := ∫ ζ : W, bell (‖ζ‖^2) with hm₀
  have R0 : 0 < R := by linarith
  let v := volume.real (closedBall (0 : W) R)
  obtain ⟨π, pπ, m₁, m₂, sup, H⟩ := exists_overlap d₁ d₂ P
  refine ⟨π, pπ, m₁, m₂, sup, fun B N N0 hN => ?_⟩
  let S (x : W × W) : WithLp 2 (W × W) := pr (S₁ x.1) (S₂ x.2)
  have cS : Continuous S := (WithLp.prod_continuous_toLp 2 W W).comp (((S₁).continuous.comp continuous_fst).prodMk ((S₂).continuous.comp continuous_snd))
  have nS (x : W × W) (h₁ : ‖x.1‖ ≤ R) (h₂ : ‖x.2‖ ≤ R) : ‖S x‖ ≤ 4*R := by
    have a₁ := (S₁).le_of_opNorm_le n₁ x.1
    have a₂ := (S₂).le_of_opNorm_le n₂ x.2
    have := pr_norm (S₁ x.1) (S₂ x.2)
    simp only [S]
    linarith
  let F (x : W × W) : ℝ := B (S x) (S x)
  have cF : Continuous F := (B.continuous.comp cS).clm_apply cS
  have nF (x : W × W) (h₁ : ‖x.1‖ ≤ R) (h₂ : ‖x.2‖ ≤ R) : |F x| ≤ N*(4*R)^2 := by
    have n := nS x h₁ h₂
    exact (hN (S x)).trans (by gcongr)
  have K := (abs_le.mp (H F _ cF nF)).2
  let p₀ (ζ : W) : ℝ := bell (‖ζ‖^2)/m₀
  let l := lapQ (q) (q') P
  have cp : Continuous p₀ := bell_cont.div_const _
  have p₀off (ζ : W) (hζ : R < ‖ζ‖) : p₀ ζ = 0 := by simp only [p₀]; rw [bell_off (hR.trans hζ.le), zero_div]
  have near' (ζ : W) : |l ζ-p₀ ζ| ≤ κ := by
    have a₁ := h₁ ζ
    have a₂ := h₂ (P ζ)
    rw [P.norm_map] at a₂
    have : l ζ-p₀ ζ = min (q ζ-p₀ ζ) (q' (P ζ)-p₀ ζ) := by rw [min_sub_sub_right]; rfl
    rw [this, abs_le]
    exact ⟨le_min (abs_le.mp a₁).1 (abs_le.mp a₂).1, (min_le_left _ _).trans (abs_le.mp a₁).2⟩
  have cl : Continuous l := lapQ_cont d₁ d₂ P
  have loff (ζ : W) (hζ : R < ‖ζ‖) : l ζ = 0 := lapQ_off d₁ d₂ P ζ hζ
  have ci {u : W → ℝ} (cu : Continuous u) (off : ∀ ζ, R < ‖ζ‖ → u ζ = 0) : Integrable u :=
    cu.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : W) R) fun ζ hζ => off ζ (by simpa using hζ))
  have cj : Continuous fun ζ : W => F (ζ, P ζ) := cF.comp (continuous_id.prodMk P.continuous)
  -- a difference with the radial density
  have diff {u : W → ℝ} (cu : Continuous u) {M : ℝ} (M0 : 0 ≤ M) (hu : ∀ ζ, ‖ζ‖ ≤ R → |u ζ| ≤ M) : |(∫ ζ, l ζ*u ζ)-∫ ζ, p₀ ζ*u ζ| ≤ κ*M*v := by
    have o : ∀ ζ ∉ closedBall (0 : W) R, l ζ*u ζ-p₀ ζ*u ζ = 0 := fun ζ hζ => by
      rw [mem_closedBall_zero_iff, not_le] at hζ
      rw [loff ζ hζ, p₀off ζ hζ, zero_mul, sub_self]
    rw [← integral_sub (ci (u := fun ζ => l ζ*u ζ) (cl.mul cu) fun ζ hζ => by rw [loff ζ hζ, zero_mul]) (ci (u := fun ζ => p₀ ζ*u ζ) (cp.mul cu) fun ζ hζ => by rw [p₀off ζ hζ, zero_mul]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero o, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun ζ hζ => ?_
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (near' ζ) (hu ζ (mem_closedBall_zero_iff.mp hζ)) (abs_nonneg _) (by positivity)
  have B0 : 0 ≤ N*(4*R)^2 := by positivity
  have e₁ := (abs_le.mp (diff cj B0 fun ζ hζ => nF _ hζ (by rw [P.norm_map]; exact hζ))).2
  have e₂ := (abs_le.mp (diff (u := fun _ => 1) continuous_const zero_le_one fun _ _ => by rw [abs_one])).1
  have p1 : ∫ ζ, p₀ ζ = 1 := by simp only [p₀]; rw [integral_div]; exact div_self m0.ne'
  simp only [mul_one, p1] at e₂
  let T := prL (S₁) ((S₂).comp (P : W →L[ℝ] W))
  have e₃ : ∫ ζ, p₀ ζ*F (ζ, P ζ) = m₀⁻¹*(m*∑ k, B (pr (S₁ (b k)) (S₂ (P (b k)))) (pr (S₁ (b k)) (S₂ (P (b k))))) := by
    have := bell_trace hm b (B.bilinearComp T T)
    have t : ∑ k, (B.bilinearComp T T) (b k) (b k) = ∑ k, B (pr (S₁ (b k)) (S₂ (P (b k)))) (pr (S₁ (b k)) (S₂ (P (b k)))) := rfl
    rw [← t, ← this, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change bell (‖ζ‖^2)/m₀*B (T ζ) (T ζ) = m₀⁻¹*(bell (‖ζ‖^2)*B (T ζ) (T ζ))
    ring
  rw [← e₃]
  change ∫ x, F x ∂π ≤ _
  have e₄ : 1-∫ ζ, l ζ ≤ κ*v := by linarith
  have e₅ := mul_le_mul_of_nonneg_left e₄ B0
  change _ ≤ N*(4*R)^2*(1-∫ ζ, l ζ) at K
  linarith
end

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]

namespace Walk
variable {p : X} (w : Walk s p)

theorem mean_prob {ε : ℝ} (ε0 : 0 < ε) : ∃ h₁, 0 < h₁ ∧ h₁ ≤ w.h₀/2 ∧ ∀ h, 0 < h → h < h₁ → ∀ y ∈ closedBall (0 : A.E) (w.r/2), ∀ L : A.E →L[ℝ] ℝ,
    |∫ ζ, w.q h y ζ*L ζ| ≤ ε*h*‖L‖ := by
  have m := bell_mass A.E
  obtain ⟨h₁, h₁0, hh₁, H₁⟩ := w.tot_pos
  obtain ⟨h₂, h₂0, hh₂, H₂⟩ := w.mean_small (ε := ε*((∫ ζ : A.E, bell (‖ζ‖^2))/2)) (by positivity)
  refine ⟨min h₁ h₂, lt_min h₁0 h₂0, (min_le_left _ _).trans hh₁, fun h h0 hh y hy L => ?_⟩
  have a := H₁ h h0.le (hh.trans_le (min_le_left _ _)) y hy
  have b := H₂ h h0 (hh.trans_le (min_le_right _ _)) y hy
  have r0 := w.r0
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith [w.h0], by linarith [hh.trans_le (min_le_left _ _), w.h0]⟩
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  have t0 : 0 < w.tot h y := (half_pos m).trans_le a
  have e : ∫ ζ, w.q h y ζ*L ζ = (w.tot h y)⁻¹*L (∫ ζ, w.g (h, y, ζ) • ζ) := by
    rw [← L.integral_comp_comm (w.g_int hh' hy' (u := fun ζ => ζ) continuous_id), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [q, map_smul, smul_eq_mul]; ring
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr t0), inv_mul_le_iff₀ t0]
  have c := L.le_opNorm (∫ ζ, w.g (h, y, ζ) • ζ)
  rw [Real.norm_eq_abs] at c
  calc _ ≤ ‖L‖*(ε*((∫ ζ : A.E, bell (‖ζ‖^2))/2)*h) := c.trans (by gcongr)
    _ = (∫ ζ : A.E, bell (‖ζ‖^2))/2*(ε*h*‖L‖) := by ring
    _ ≤ _ := by gcongr

end Walk
end HarmonicMaps
