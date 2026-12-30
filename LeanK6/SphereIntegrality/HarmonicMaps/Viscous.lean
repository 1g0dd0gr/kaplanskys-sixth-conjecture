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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Subsolutions in the viscosity sense

The harmonic maps to the space of norms are limits of discrete maps and only
Lipschitz. The inequalities for convex functions of the maps are used in the
sense of second order expansions from above (`Vis`). This file proves the
strong maximum principle (`Vis.strong`) and the stability under limits. -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set
open scoped RealInnerProductSpace

section Jet
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function has the second order expansion `p`, `B` from above at `x`. -/
def Above (f : V → ℝ) (x : V) (p : V →L[ℝ] ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), f (x+z) ≤ f x+p z+B z z+ε*‖z‖^2

/-- Expansions from above have nonnegative trace along the frame `ξ`. -/
def Vis {κ : Type*} [Fintype κ] (ξ : κ → V) (f : V → ℝ) (x : V) : Prop :=
  ∀ p B, Above f x p B → 0 ≤ ∑ k, B (ξ k) (ξ k)

theorem Above.of_le {f g : V → ℝ} {x : V} {p : V →L[ℝ] ℝ} {B : V →L[ℝ] V →L[ℝ] ℝ} (h : Above g x p B)
    (le : ∀ᶠ z in 𝓝 (0 : V), f (x+z) ≤ g (x+z)) (eq : f x = g x) : Above f x p B := fun ε ε0 => by
  filter_upwards [h ε ε0, le] with z h₁ h₂
  rw [eq]; exact h₂.trans h₁

theorem small_cube {C : ℝ} {ε : ℝ} (ε0 : 0 < ε) {r : V → ℝ} (h : ∀ᶠ z in 𝓝 (0 : V), r z ≤ C*‖z‖^3) :
    ∀ᶠ z in 𝓝 (0 : V), r z ≤ ε*‖z‖^2 := by
  have c : Tendsto (fun z : V => C*‖z‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : V => C*‖z‖ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h, c.eventually (gt_mem_nhds ε0)] with z h₁ h₂
  calc r z ≤ C*‖z‖^3 := h₁
    _ = C*‖z‖*‖z‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂.le (sq_nonneg _)

end Jet

/-- The inner product as a bilinear form. -/
def dot (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

theorem dot_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) : dot V v w = ⟪v, w⟫ := rfl

section Strong
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ : Type*} [Fintype κ]

/-- The strong maximum principle of Hopf. -/
theorem Vis.strong [FiniteDimensional ℝ V] (b : OrthonormalBasis κ ℝ V) {f : V → ℝ} {z : V} {S m : ℝ}
    (cf : UpperSemicontinuousOn f (ball z S)) (vis : ∀ x ∈ ball z S, Vis b f x) (le : ∀ x ∈ ball z S, f x ≤ m)
    (eq : f z = m) : ∀ y ∈ ball z (S/2), f y = m := by
  intro y hy
  have dy := mem_ball_iff_norm.mp hy
  have S0 : 0 < S := by linarith [norm_nonneg (y-z)]
  by_contra ne
  have yS : y ∈ ball z S := ball_subset_ball (by linarith) hy
  -- the first point where the maximum is attained
  let A : Set V := closedBall y ‖y-z‖ ∩ {x | f x = m}
  have sub : closedBall y ‖y-z‖ ⊆ ball z S := fun x hx => by
    have := mem_closedBall_iff_norm.mp hx
    rw [mem_ball_iff_norm]
    calc ‖x-z‖ = ‖(x-y)+(y-z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  have cA : IsCompact A := by
    refine (isCompact_closedBall y _).of_isClosed_subset ?_ inter_subset_left
    have : A = closedBall y ‖y-z‖ ∩ f ⁻¹' Ici m := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.ge⟩, fun h => ⟨h.1, le_antisymm (le x (sub h.1)) h.2⟩⟩
    rw [this]
    obtain ⟨u, cu, hu⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp (cf.mono sub) m
    rw [hu]
    exact isClosed_closedBall.inter cu
  have zA : z ∈ A := ⟨by rw [mem_closedBall_iff_norm, norm_sub_rev], eq⟩
  obtain ⟨x₀, ⟨hx₀, fx₀⟩, least⟩ := cA.exists_isMinOn ⟨z, zA⟩ (f := fun x => ‖x-y‖) (by fun_prop)
  have fx₀ : f x₀ = m := fx₀
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x₀-y‖ := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ne ?_)
    rw [← h]; exact fx₀
  have below {x : V} (hx : ‖x-y‖ < r) : f x < m := by
    have hx' : x ∈ closedBall y ‖y-z‖ := by
      rw [mem_closedBall_iff_norm]
      have := mem_closedBall_iff_norm.mp hx₀
      linarith
    refine lt_of_le_of_ne (le x (sub hx')) fun h => ?_
    have := least ⟨hx', h⟩
    simp only [mem_ofPred_eq] at this
    linarith
  -- a small ball around that point
  let N : ℝ := Fintype.card κ
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨s₁, s₁0, hs₁⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ (sub hx₀)
  let s := min (s₁/2) (r/(12*(N+1)))
  have s0 : 0 < s := lt_min (by positivity) (by positivity)
  have ss : s < s₁ := (min_le_left _ _).trans_lt (by linarith)
  have sr : 12*(N+1)*s ≤ r := by
    have : s ≤ r/(12*(N+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have inS : closedBall x₀ s ⊆ ball z S := (closedBall_subset_ball ss).trans hs₁
  -- the barrier
  let K := 4*(N+1)/r^2
  have K0 : 0 < K := by positivity
  have Kr : K*r^2 = 4*(N+1) := div_mul_cancel₀ _ (by positivity)
  let ρ (x : V) : ℝ := ‖x-y‖^2-r^2
  let h (x : V) : ℝ := -ρ x+K*ρ x^2-‖x-x₀‖^2
  have ch : Continuous h := by simp only [h, ρ]; fun_prop
  have h0 : h x₀ = 0 := by simp only [h, ρ, ← hr]; simp
  have ρs {x : V} (hx : x ∈ closedBall x₀ s) : |ρ x| ≤ 3*r*s ∧ r/2 ≤ ‖x-y‖ := by
    have hx := mem_closedBall_iff_norm.mp hx
    have a₁ : ‖x-y‖ ≤ r+s := by
      calc ‖x-y‖ = ‖(x-x₀)+(x₀-y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by rw [← hr]; linarith
    have a₂ : r-s ≤ ‖x-y‖ := by
      have : ‖x₀-y‖ ≤ ‖x-y‖+‖x-x₀‖ := by
        calc ‖x₀-y‖ = ‖(x-y)-(x-x₀)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      rw [← hr] at this
      linarith
    have s2 : 12*s ≤ r := by nlinarith [mul_nonneg N0 s0.le]
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, by linarith⟩ <;> simp only [ρ] <;> nlinarith [norm_nonneg (x-y)]
  have Kρ {x : V} (hx : x ∈ closedBall x₀ s) : K*|ρ x| * (N+1) ≤ N+1 := by
    have := (ρs hx).1
    have e : K*(3*r*s)*(N+1) ≤ K*r^2/4 := by
      have : 3*r*s*(N+1) ≤ r^2/4 := by nlinarith
      nlinarith
    rw [Kr] at e
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this K0.le) (by positivity : 0 ≤ N+1)
    linarith
  let T : Set V := sphere x₀ s ∩ {x | 0 ≤ h x}
  have cT : IsCompact T := (isCompact_sphere x₀ s).inter_right (isClosed_le continuous_const ch)
  have fT {x : V} (hx : x ∈ T) : f x < m := by
    refine below ?_
    have hs := mem_sphere_iff_norm.mp hx.1
    have xc : x ∈ closedBall x₀ s := sphere_subset_closedBall hx.1
    have nn : 0 ≤ h x := hx.2
    have k₁ : K*|ρ x| ≤ 1 := le_of_mul_le_mul_right ((Kρ xc).trans_eq (one_mul _).symm) (by positivity)
    by_contra big
    rw [not_lt] at big
    have ρ0 : 0 ≤ ρ x := by simp only [ρ]; nlinarith
    rw [abs_of_nonneg ρ0] at k₁
    simp only [h, hs] at nn
    nlinarith [mul_le_mul_of_nonneg_right k₁ ρ0]
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ sphere x₀ s, f x+ε*h x < m := by
    have cfT : UpperSemicontinuousOn f T := cf.mono ((inter_subset_left.trans sphere_subset_closedBall).trans inS)
    have neg {ε : ℝ} (ε0 : 0 < ε) {x : V} (hx : x ∈ sphere x₀ s) (hT : x ∉ T) : f x+ε*h x < m := by
      have : h x < 0 := by
        by_contra no
        exact hT ⟨hx, not_lt.mp no⟩
      linarith [le x (inS (sphere_subset_closedBall hx)), mul_neg_of_pos_of_neg ε0 this]
    rcases T.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun x hx => neg one_pos hx (by simp [e])⟩
    · obtain ⟨t, ht, mt⟩ := cfT.exists_isMaxOn ne cT
      obtain ⟨t', ht', mt'⟩ := cT.exists_isMaxOn ne ch.continuousOn
      have d := sub_pos.mpr (fT ht)
      have p : 0 ≤ h t' := ht'.2
      refine ⟨(m-f t)/(h t'+1), by positivity, fun x hx => ?_⟩
      by_cases hT : x ∈ T
      · have a₁ : f x ≤ f t := mt hT
        have a₂ : h x ≤ h t' := mt' hT
        have a₃ : (m-f t)/(h t'+1)*h x < m-f t := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      · exact neg (by positivity) hx hT
  -- the maximum of the sum is attained in the interior
  obtain ⟨x₁, hx₁, mx₁⟩ := ((cf.mono inS).add (g := fun x => ε*h x)
    (continuous_const.mul ch).continuousOn.upperSemicontinuousOn).exists_isMaxOn
      ⟨x₀, mem_closedBall_self s0.le⟩ (isCompact_closedBall x₀ s)
  have top : m ≤ f x₁+ε*h x₁ := by
    have := mx₁ (mem_closedBall_self s0.le)
    simp only [mem_ofPred_eq, h0, mul_zero, add_zero, fx₀] at this
    exact this
  have in₁ : x₁ ∈ ball x₀ s := by
    refine lt_of_le_of_ne (mem_closedBall.mp hx₁) fun e => ?_
    linarith [hε x₁ (mem_sphere.mpr e)]
  let w := x₁-y
  let p : V →L[ℝ] ℝ := (-ε) • ((-2+4*K*ρ x₁) • dot V w-(2 : ℝ) • dot V (x₁-x₀))
  let B : V →L[ℝ] V →L[ℝ] ℝ := (-ε) • ((-2+2*K*ρ x₁) • dot V+(4*K) • (dot V w).smulRight (dot V w))
  have Be (z : V) : B z z = -ε*((-2+2*K*ρ x₁)*‖z‖^2+4*K*⟪w, z⟫^2) := by
    simp only [B, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply, dot_apply,
      smul_eq_mul, real_inner_self_eq_norm_sq]
    ring
  have ab : Above f x₁ p B := fun δ δ0 => by
    have cube : ∀ᶠ z in 𝓝 (0 : V), -ε*(K*(4*⟪w, z⟫*‖z‖^2+‖z‖^4)) ≤ ε*K*4*‖w‖*‖z‖^3 := .of_forall fun z => by
      have c := neg_le_of_abs_le (abs_real_inner_le_norm w z)
      have : 0 ≤ ε*K := by positivity
      have n4 : 0 ≤ ‖z‖^4 := by positivity
      have : -(4*⟪w, z⟫*‖z‖^2+‖z‖^4) ≤ 4*‖w‖*‖z‖^3 := by nlinarith [sq_nonneg ‖z‖]
      nlinarith
    have inn : ∀ᶠ z in 𝓝 (0 : V), x₁+z ∈ ball x₀ s := by
      have : Tendsto (fun z => x₁+z) (𝓝 0) (𝓝 (x₁+0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.eventually (isOpen_ball.mem_nhds in₁)
    filter_upwards [small_cube δ0 cube, inn] with z h₁ h₂
    have h₃ := mx₁ (ball_subset_closedBall h₂)
    simp only [mem_ofPred_eq] at h₃
    have e₁ : ‖x₁+z-y‖^2 = ‖w‖^2+2*⟪w, z⟫+‖z‖^2 := by
      rw [show x₁+z-y = w+z by simp only [w]; abel]; exact norm_add_sq_real _ _
    have e₂ : ‖x₁+z-x₀‖^2 = ‖x₁-x₀‖^2+2*⟪x₁-x₀, z⟫+‖z‖^2 := by
      rw [show x₁+z-x₀ = (x₁-x₀)+z by abel]; exact norm_add_sq_real _ _
    have e₃ : h (x₁+z)-h x₁ = (-2+4*K*ρ x₁)*⟪w, z⟫-2*⟪x₁-x₀, z⟫+((-2+2*K*ρ x₁)*‖z‖^2+4*K*⟪w, z⟫^2)+
        K*(4*⟪w, z⟫*‖z‖^2+‖z‖^4) := by
      simp only [h, ρ, e₁, e₂, w]; ring
    have pe : p z = -ε*((-2+4*K*ρ x₁)*⟪w, z⟫-2*⟪x₁-x₀, z⟫) := by
      simp only [p, _root_.smul_apply, _root_.sub_apply, dot_apply, smul_eq_mul]
    rw [Be, pe]
    have e₄ : ε*(h (x₁+z)-h x₁) = ε*((-2+4*K*ρ x₁)*⟪w, z⟫-2*⟪x₁-x₀, z⟫)+
        ε*((-2+2*K*ρ x₁)*‖z‖^2+4*K*⟪w, z⟫^2)+ε*(K*(4*⟪w, z⟫*‖z‖^2+‖z‖^4)) := by rw [e₃]; ring
    linarith
  have tr := vis x₁ (inS hx₁) p B ab
  have n₁ (k : κ) : ‖b k‖ = 1 := b.orthonormal.1 k
  simp only [Be, n₁, one_pow, mul_one] at tr
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at tr
  have parseval : ∑ k, ⟪w, b k⟫^2 = ‖w‖^2 := by
    rw [← b.sum_sq_norm_inner_left w]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [parseval] at tr
  have k₁ := Kρ hx₁
  have k₂ := (ρs hx₁).2
  have k₃ : K*r^2 ≤ 4*K*‖w‖^2 := by
    have : r^2 ≤ 4*‖w‖^2 := by simp only [w]; nlinarith
    nlinarith
  have k₄ : -(N+1) ≤ K*ρ x₁*(N+1) := by
    have := neg_abs_le (ρ x₁)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this K0.le) (by positivity : 0 ≤ N+1)
    linarith
  have k₅ : 0 < N*(-2+2*K*ρ x₁)+4*K*‖w‖^2 := by
    rw [Kr] at k₃
    have : -N ≤ K*ρ x₁*N := by
      have := (Kρ hx₁)
      have h₁ : K*|ρ x₁| ≤ 1 := le_of_mul_le_mul_right (this.trans_eq (one_mul _).symm) (by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (neg_abs_le (ρ x₁)) K0.le
      nlinarith
    linarith
  change 0 ≤ -ε*(N*(-2+2*K*ρ x₁)+4*K*‖w‖^2) at tr
  nlinarith
end Strong

section Limit
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ ι : Type*} [Fintype κ]

/-- Relaxed limits of subsolutions are subsolutions. -/
theorem Vis.limit [ProperSpace V] {l : Filter ι} {ξ : ι → V → κ → V} {f : ι → V → ℝ} {g : V → ℝ}
    {x : V} {η : κ → V} {s : ℝ} (s0 : 0 < s) (cf : ∀ᶠ i in l, ContinuousOn (f i) (closedBall x s))
    (up : ∀ y ∈ closedBall x s, ∀ δ > 0, ∀ᶠ q in 𝓝 y ×ˢ l, f q.2 q.1 ≤ g y+δ)
    (low : ∀ δ > 0, ∀ r > 0, ∃ᶠ i in l, ∃ y ∈ ball x r, g x-δ ≤ f i y)
    (frame : ∀ ε > 0, ∃ r > 0, ∀ᶠ i in l, ∀ y ∈ ball x r, ∀ k, ‖ξ i y k-η k‖ ≤ ε)
    (vis : ∀ᶠ i in l, ∀ y ∈ ball x s, Vis (ξ i y) (f i) y) : Vis η g x := by
  intro p B ab
  by_contra neg
  rw [not_le] at neg
  let Q (ε : ℝ) (ζ : κ → V) : ℝ := ∑ k, B (ζ k) (ζ k)+2*ε*∑ k, ‖ζ k‖^2
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ Q ε η < 0 := by
    have c : Continuous fun ε => Q ε η := by simp only [Q]; fun_prop
    have : Q 0 η < 0 := by simpa [Q] using neg
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (c.continuousAt.eventually (gt_mem_nhds this))
    exact ⟨r/2, by positivity, hr (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  obtain ⟨ε', ε'0, hε'⟩ : ∃ ε' > 0, ∀ ζ : κ → V, (∀ k, ‖ζ k-η k‖ ≤ ε') → Q ε ζ < 0 := by
    have c : Continuous fun ζ : κ → V => Q ε ζ := by simp only [Q]; fun_prop
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (c.continuousAt.eventually (gt_mem_nhds hε))
    refine ⟨r/2, by positivity, fun ζ h => hr (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun k => ?_)
      (half_lt_self r0))⟩
    rw [dist_eq_norm]; exact h k
  obtain ⟨r₁, r₁0, hr₁⟩ := frame ε' ε'0
  obtain ⟨r₂, r₂0, hr₂⟩ := Metric.eventually_nhds_iff.mp (ab ε ε0)
  let s' := min s (r₂/2)
  have s'0 : 0 < s' := lt_min s0 (by positivity)
  let r := min r₁ s'
  have r0 : 0 < r := lt_min r₁0 s'0
  let Φ (y : V) : ℝ := p (y-x)+B (y-x) (y-x)+2*ε*‖y-x‖^2
  have cΦ : Continuous Φ := by simp only [Φ]; fun_prop
  have gΦ (y : V) (hy : y ∈ closedBall x s') : g y ≤ g x+Φ y-ε*‖y-x‖^2 := by
    have := hr₂ (y := y-x) (by
      rw [dist_zero_right]
      have := mem_closedBall_iff_norm.mp hy
      have := min_le_right s (r₂/2)
      linarith)
    rw [add_sub_cancel] at this
    simp only [Φ]; linarith
  let σ := ε*r^2
  have σ0 : 0 < σ := by positivity
  let C := closedBall x s' \ ball x r
  have cC : IsCompact C := (isCompact_closedBall x s').diff isOpen_ball
  have far : ∀ᶠ i in l, ∀ y ∈ C, f i y-Φ y < g x-σ/2 := by
    have loc (y : V) (hy : y ∈ C) : ∃ U ∈ 𝓝 y, ∀ᶠ i in l, ∀ y' ∈ U, f i y'-Φ y' < g x-σ/2 := by
      have h₁ := up y (closedBall_subset_closedBall (min_le_left _ _) hy.1) (σ/8) (by positivity)
      obtain ⟨P, hP, P', hP', hh⟩ := Filter.eventually_prod_iff.mp h₁
      have h₂ : ∀ᶠ y' in 𝓝 y, Φ y-σ/8 < Φ y' := cΦ.continuousAt.eventually (lt_mem_nhds (by linarith))
      refine ⟨{y' | P y' ∧ Φ y-σ/8 < Φ y'}, hP.and h₂, hP'.mono fun i hi y' hy' => ?_⟩
      have a₁ := hh hy'.1 hi
      have a₂ := gΦ y hy.1
      have a₃ : r ≤ ‖y-x‖ := by
        have := hy.2
        rwa [mem_ball_iff_norm, not_lt] at this
      have a₄ : σ ≤ ε*‖y-x‖^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le a₃ 2) ε0.le
      have a₅ : Φ y-σ/8 < Φ y' := hy'.2
      simp only at a₁
      linarith
    choose! U hU hU' using loc
    obtain ⟨t, tC, cov⟩ := cC.elim_nhds_subcover U hU
    filter_upwards [(Filter.eventually_all_finset t).mpr fun y hy => hU' y (tC y hy)] with i hi y hy
    obtain ⟨y', hy', m⟩ := mem_iUnion₂.mp (cov hy)
    exact hi y' hy' y m
  obtain ⟨r₃, r₃0, hr₃⟩ : ∃ r₃ > 0, ∀ y ∈ ball x r₃, Φ y < σ/8 := by
    have : Φ x = 0 := by simp [Φ]
    exact Metric.eventually_nhds_iff.mp (cΦ.continuousAt.eventually (gt_mem_nhds (by rw [this]; positivity)))
  obtain ⟨i, ⟨y₀, hy₀, ly₀⟩, ⟨ci, fi⟩, vi, ri⟩ := ((low (σ/8) (by positivity) (min r₃ s') (lt_min r₃0 s'0)).and_eventually
    ((cf.and far).and (vis.and hr₁))).exists
  have ys : y₀ ∈ closedBall x s' := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hy₀)
  have cs : closedBall x s' ⊆ closedBall x s := closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨y, hy, my⟩ := (isCompact_closedBall x s').exists_isMaxOn ⟨y₀, ys⟩ (f := fun y => f i y-Φ y)
    ((ci.mono cs).sub cΦ.continuousOn)
  have val : g x-σ/4 < f i y-Φ y := by
    have h₁ := my ys
    have h₂ := hr₃ y₀ (ball_subset_ball (min_le_left _ _) hy₀)
    simp only [mem_ofPred_eq] at h₁
    linarith
  have yr : y ∈ ball x r := by
    by_contra no
    linarith [fi y ⟨hy, no⟩]
  have ys' : y ∈ ball x s' := ball_subset_ball (min_le_right _ _) yr
  let p' : V →L[ℝ] ℝ := p+B (y-x)+B.flip (y-x)+(4*ε) • dot V (y-x)
  let B' : V →L[ℝ] V →L[ℝ] ℝ := B+(2*ε) • dot V
  have B'e (z : V) : B' z z = B z z+2*ε*‖z‖^2 := by
    simp only [B', _root_.add_apply, _root_.smul_apply, dot_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  have ab' : Above (f i) y p' B' := fun δ δ0 => by
    have inn : ∀ᶠ z in 𝓝 (0 : V), y+z ∈ ball x s' := by
      have : Tendsto (fun z => y+z) (𝓝 0) (𝓝 (y+0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.eventually (isOpen_ball.mem_nhds ys')
    filter_upwards [inn] with z hz
    have h₁ := my (ball_subset_closedBall hz)
    simp only [mem_ofPred_eq] at h₁
    have h₂ : Φ (y+z)-Φ y = p' z+B' z z := by
      have e : y+z-x = (y-x)+z := by abel
      have n := norm_add_sq_real (y-x) z
      simp only [Φ, e, n, B'e, p', map_add, _root_.add_apply, _root_.smul_apply, dot_apply, smul_eq_mul,
        ContinuousLinearMap.flip_apply]
      ring
    have : 0 ≤ δ*‖z‖^2 := by positivity
    linarith
  have tr := vi y (ball_subset_ball (min_le_left _ _) ys') p' B' ab'
  have := hε' (ξ i y) (ri y (ball_subset_ball (min_le_left _ _) yr))
  simp only [B'e, Finset.sum_add_distrib, ← Finset.mul_sum] at tr
  exact absurd tr (not_le.mpr this)
end Limit
end HarmonicMaps
