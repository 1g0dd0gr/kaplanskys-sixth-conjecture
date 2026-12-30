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

public import LeanK6.SphereIntegrality.HarmonicMaps.Viscous
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Couplings

The distance between two values of a harmonic map is a subsolution on pairs of
points for every coupling of the two operators. The synchronous coupling shows
that `y ↦ D y (y+h)` is subharmonic (`Vis.diagonal`). The mirror coupling
bounds the Lipschitz constant at small distances by the one at a fixed
distance (`mirror`). -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set
open scoped RealInnerProductSpace

section Expand
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem Above.of_max {f φ : V → ℝ} {x : V} {p : V →L[ℝ] ℝ} {B : V →L[ℝ] V →L[ℝ] ℝ} (h : Above φ x p B)
    (max : ∀ᶠ z in 𝓝 (0 : V), f (x+z)-φ (x+z) ≤ f x-φ x) : Above f x p B := fun ε ε0 => by
  filter_upwards [h ε ε0, max] with z h₁ h₂
  linarith

theorem Above.add {f g : V → ℝ} {x : V} {p q : V →L[ℝ] ℝ} {B C : V →L[ℝ] V →L[ℝ] ℝ} (h : Above f x p B)
    (h' : Above g x q C) : Above (fun z => f z+g z) x (p+q) (B+C) := fun ε ε0 => by
  filter_upwards [h (ε/2) (half_pos ε0), h' (ε/2) (half_pos ε0)] with z h₁ h₂
  simp only [_root_.add_apply]
  linarith

theorem Above.const_mul {f : V → ℝ} {x : V} {p : V →L[ℝ] ℝ} {B : V →L[ℝ] V →L[ℝ] ℝ} (h : Above f x p B) {c : ℝ}
    (c0 : 0 < c) : Above (fun z => c*f z) x (c • p) (c • B) := fun ε ε0 => by
  filter_upwards [h (ε/c) (by positivity)] with z h₁
  have := mul_le_mul_of_nonneg_left h₁ c0.le
  simp only [_root_.smul_apply, smul_eq_mul]
  calc _ ≤ _ := this
    _ = _ := by field_simp

theorem above_sq (k : ℝ) (T : V →L[ℝ] F) (c : F) (x : V) : Above (fun z => k*‖T z-c‖^2) x
    ((2*k) • (dot F (T x-c)).comp T) (k • (dot F).bilinearComp T T) := fun ε ε0 => .of_forall fun z => by
  have e : T (x+z)-c = (T x-c)+T z := by rw [map_add]; abel
  have := norm_add_sq_real (T x-c) (T z)
  have p : 0 ≤ ε*‖z‖^2 := by positivity
  simp only [e, this, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
    dot_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  linarith

theorem sqrt_upper {t : ℝ} (h : -1 ≤ t) : Real.sqrt (1+t) ≤ 1+t/2-t^2/8+t^3/16 := by
  have h' : 0 ≤ t^2*(t+1) := mul_nonneg (sq_nonneg t) (by linarith)
  refine Real.sqrt_le_iff.mpr ⟨by nlinarith [sq_nonneg (t+1), sq_nonneg (t-1), sq_nonneg t], ?_⟩
  have : (1+t/2-t^2/8+t^3/16)^2-(1+t) = t^4*(t^2-4*t+20)/256 := by ring
  nlinarith [mul_nonneg (by positivity : 0 ≤ t^4) (by nlinarith [sq_nonneg (t-2)] : 0 ≤ t^2-4*t+20)]

/-- The expansion of the norm away from zero. -/
theorem norm_upper {w d : F} (h : w ≠ 0) (hd : ‖d‖ ≤ ‖w‖) : ‖w+d‖ ≤ ‖w‖+⟪w, d⟫/‖w‖+
    (‖d‖^2-(⟪w, d⟫/‖w‖)^2)/(2*‖w‖)+(3/‖w‖^2)*‖d‖^3 := by
  have r0 : 0 < ‖w‖ := norm_pos_iff.mpr h
  obtain ⟨r, hr⟩ : ∃ r, r = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ‖d‖ := ⟨_, rfl⟩
  have cs := abs_real_inner_le_norm w d
  obtain ⟨e, he⟩ : ∃ e, e = ⟪w, d⟫/‖w‖ := ⟨_, rfl⟩
  have we : ⟪w, d⟫ = r*e := by rw [he, hr]; field_simp
  rw [← hr] at r0 hd ⊢
  rw [← hn] at hd ⊢
  have n0 : 0 ≤ n := hn ▸ norm_nonneg _
  have eb : |e| ≤ n := by
    rw [we, abs_mul, ← hr, ← hn, abs_of_pos r0] at cs
    exact le_of_mul_le_mul_left cs r0
  rw [we]
  have e' : r*e/r = e := by field_simp
  rw [e']
  let t := (2*r*e+n^2)/r^2
  have ts : ‖w+d‖^2 = r^2*(1+t) := by
    rw [norm_add_sq_real, we, ← hr, ← hn]; simp only [t]; field_simp; ring
  have t1 : -1 ≤ t := by
    have : 0 ≤ r^2*(1+t) := ts ▸ sq_nonneg _
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have s : ‖w+d‖ = r*Real.sqrt (1+t) := by
    rw [← Real.sqrt_sq (norm_nonneg (w+d)), ts, Real.sqrt_mul (by positivity), Real.sqrt_sq r0.le]
  rw [s]
  refine (mul_le_mul_of_nonneg_left (sqrt_upper t1) r0.le).trans ?_
  -- the remainder is cubic
  obtain ⟨a, b, ea, eb'⟩ : ∃ a b : ℝ, e = a*n ∧ n = b*r := by
    rcases eq_or_ne n 0 with z | nz
    · refine ⟨0, 0, ?_, by rw [z]; ring⟩
      rw [z] at eb
      rw [zero_mul]; exact abs_eq_zero.mp (le_antisymm eb (abs_nonneg _))
    · exact ⟨e/n, n/r, by field_simp, by field_simp⟩
  have b0 : 0 ≤ b := by
    by_contra no
    rw [not_le] at no
    nlinarith
  have b1 : b ≤ 1 := by
    rw [eb'] at hd
    exact le_of_mul_le_mul_right (hd.trans_eq (one_mul _).symm) r0
  rcases b0.eq_or_lt with z | bpos
  · have n₀ : n = 0 := by rw [eb', ← z, zero_mul]
    have e₀ : e = 0 := by rw [ea, n₀, mul_zero]
    have t₀ : t = 0 := by simp only [t]; rw [e₀, n₀]; ring
    rw [t₀, e₀, n₀]
    simp
  have npos : 0 < n := by rw [eb']; positivity
  have a1 : |a| ≤ 1 := by
    rw [ea, abs_mul, abs_of_pos npos] at eb
    exact le_of_mul_le_mul_right (eb.trans_eq (one_mul _).symm) npos
  have te : t = 2*a*b+b^2 := by simp only [t, ea, eb']; field_simp
  rw [ea, eb', te]
  have goal : r+a*(b*r)+((b*r)^2-(a*(b*r))^2)/(2*r)+3/r^2*(b*r)^3-
      r*(1+(2*a*b+b^2)/2-(2*a*b+b^2)^2/8+(2*a*b+b^2)^3/16) =
        r*b^3*(3+(4*a+b)/8-(2*a+b)^3/16) := by field_simp; ring
  have := abs_le.mp a1
  have k₁ : (2*a+b)^3 ≤ 27 := by
    have : 2*a+b ≤ 3 := by linarith
    nlinarith [sq_nonneg (2*a+b), sq_nonneg (2*a+b+3)]
  have : 0 ≤ r*b^3*(3+(4*a+b)/8-(2*a+b)^3/16) := by
    have : 0 ≤ 3+(4*a+b)/8-(2*a+b)^3/16 := by linarith
    positivity
  linarith

theorem above_norm (T : V →L[ℝ] F) {x : V} (h : T x ≠ 0) : Above (fun z => ‖T z‖) x
    (‖T x‖⁻¹ • (dot F (T x)).comp T) ((2*‖T x‖)⁻¹ • ((dot F).bilinearComp T T-
      (‖T x‖^2)⁻¹ • ((dot F (T x)).comp T).smulRight ((dot F (T x)).comp T))) := fun ε ε0 => by
  have r0 : 0 < ‖T x‖ := norm_pos_iff.mpr h
  have cube : ∀ᶠ z in 𝓝 (0 : V), (3/‖T x‖^2)*‖T z‖^3 ≤ 3/‖T x‖^2*‖T‖^3*‖z‖^3 := .of_forall fun z => by
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact T.le_opNorm z
  have small : ∀ᶠ z in 𝓝 (0 : V), ‖T z‖ ≤ ‖T x‖ := by
    have : Tendsto (fun z => ‖T z‖) (𝓝 0) (𝓝 ‖T 0‖) := T.continuous.norm.tendsto 0
    rw [map_zero, norm_zero] at this
    exact (this.eventually (gt_mem_nhds r0)).mono fun z hz => hz.le
  filter_upwards [small_cube ε0 cube, small] with z h₁ h₂
  have := norm_upper h h₂
  simp only [map_add, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, dot_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.smulRight_apply, real_inner_self_eq_norm_sq]
  refine this.trans (le_trans (add_le_add_right h₁ _) (le_of_eq ?_))
  field_simp

theorem above_bil (p : F →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ) (T : V →L[ℝ] F) (c : F) (x : V) :
    Above (fun z => p (T z-c)+B (T z-c) (T z-c)) x ((p+B (T x-c)+B.flip (T x-c)).comp T) (B.bilinearComp T T) :=
  fun ε ε0 => .of_forall fun z => by
    have e : T (x+z)-c = (T x-c)+T z := by rw [map_add]; abel
    have p : 0 ≤ ε*‖z‖^2 := by positivity
    beta_reduce
    rw [e]
    simp only [map_add, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.flip_apply]
    linarith
end Expand

section Pairs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*} [Fintype κ]

/-- A pair of points. -/
def pr (x x' : E) : WithLp 2 (E × E) := WithLp.toLp 2 (x, x')

/-- The first point, the second point and their difference as linear maps. -/
def one (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E
def two (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : WithLp 2 (E × E) →L[ℝ] E := WithLp.sndL 2 ℝ E E

@[simp] theorem one_pr (x x' : E) : one E (pr x x') = x := rfl
@[simp] theorem two_pr (x x' : E) : two E (pr x x') = x' := rfl

theorem pr_sq (z : WithLp 2 (E × E)) : ‖z‖^2 = ‖one E z‖^2+‖two E z‖^2 := WithLp.prod_norm_sq_eq_of_L2 z

theorem one_le (z : WithLp 2 (E × E)) : ‖one E z‖ ≤ ‖z‖ :=
  abs_le_of_sq_le_sq' (by have := pr_sq z; nlinarith [sq_nonneg ‖two E z‖]) (norm_nonneg _) |>.2

theorem two_le (z : WithLp 2 (E × E)) : ‖two E z‖ ≤ ‖z‖ :=
  abs_le_of_sq_le_sq' (by have := pr_sq z; nlinarith [sq_nonneg ‖one E z‖]) (norm_nonneg _) |>.2

theorem interior_max {V : Type*} [NormedAddCommGroup V] {f φ : V → ℝ} {S : Set V} {x : V} (h : S ∈ 𝓝 x)
    (max : ∀ y ∈ S, f y-φ y ≤ f x-φ x) : ∀ᶠ z in 𝓝 (0 : V), f (x+z)-φ (x+z) ≤ f x-φ x := by
  have : Tendsto (fun z => x+z) (𝓝 0) (𝓝 (x+0)) := (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at this
  exact (this.eventually h).mono fun z hz => max _ hz

/-- The synchronous coupling. -/
theorem Vis.diagonal [FiniteDimensional ℝ E] (b : OrthonormalBasis κ ℝ E) {D : E → E → ℝ} {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (cD : Continuous fun z : WithLp 2 (E × E) => D (one E z) (two E z))
    (lip : ∀ y y' y'', D y y'-D y y'' ≤ Λ*‖y'-y''‖)
    (vis : ∀ y y', Vis (fun k => pr (b k) (b k)) (fun z => D (one E z) (two E z)) (pr y y')) (h x : E) :
    Vis b (fun y => D y (y+h)) x := by
  intro p B ab
  by_contra neg
  rw [not_le] at neg
  let N : ℝ := Fintype.card κ
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∑ k, B (b k) (b k)+2*ε*N < 0 := by
    refine ⟨-(∑ k, B (b k) (b k))/(4*(N+1)), by have := neg_pos.mpr neg; positivity, ?_⟩
    have : 2*(-(∑ k, B (b k) (b k))/(4*(N+1)))*N = -(∑ k, B (b k) (b k))*(N/(2*(N+1))) := by field_simp; ring
    rw [this]
    have : N/(2*(N+1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  obtain ⟨r₀, r₀0, hr₀⟩ := Metric.eventually_nhds_iff.mp (ab ε ε0)
  let r := r₀/2
  have r0 : 0 < r := by positivity
  let m : ℝ := 8*Λ/r+64*Λ^2/(ε*r^2)+1
  have m0 : 0 < m := by positivity
  have m₁ : 8*Λ ≤ m*r := by
    have : 8*Λ/r*r = 8*Λ := div_mul_cancel₀ _ r0.ne'
    have : 0 ≤ (64*Λ^2/(ε*r^2)+1)*r := by positivity
    simp only [m]; nlinarith
  have m₂ : 64*Λ^2 ≤ m*(ε*r^2) := by
    have : 64*Λ^2/(ε*r^2)*(ε*r^2) = 64*Λ^2 := div_mul_cancel₀ _ (by positivity)
    have : 0 ≤ (8*Λ/r+1)*(ε*r^2) := by positivity
    simp only [m]; nlinarith
  let W := pr x (x+h)
  let B₀ : E →L[ℝ] E →L[ℝ] ℝ := B+(2*ε) • dot E
  have B₀e (z : E) : B₀ z z = B z z+2*ε*‖z‖^2 := by
    simp only [B₀, _root_.add_apply, _root_.smul_apply, dot_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  let T : WithLp 2 (E × E) →L[ℝ] E := two E-one E
  let φ (z : WithLp 2 (E × E)) : ℝ := (p (one E z-x)+B₀ (one E z-x) (one E z-x))+m*‖T z-h‖^2
  have cφ : Continuous φ := by simp only [φ]; fun_prop
  obtain ⟨q, hq, mq⟩ := (isCompact_closedBall W r).exists_isMaxOn ⟨W, mem_closedBall_self r0.le⟩
    (cD.sub cφ).continuousOn
  have hq' := mem_closedBall_iff_norm.mp hq
  have q₁ : ‖one E q-x‖ ≤ r := by
    have := one_le (q-W)
    rw [map_sub] at this
    exact this.trans hq'
  have a₁ : D (one E W) (two E W)-φ W ≤ D (one E q) (two E q)-φ q := mq (mem_closedBall_self r0.le)
  have φW : φ W = 0 := by simp [φ, W, T]
  have a₂ := hr₀ (y := one E q-x) (by rw [dist_zero_right]; exact q₁.trans_lt (half_lt_self r₀0))
  rw [add_sub_cancel] at a₂
  have a₃ := lip (one E q) (two E q) (one E q+h)
  have tq : two E q-(one E q+h) = T q-h := by simp only [T, _root_.sub_apply]; abel
  rw [tq] at a₃
  have a₄ : D (one E W) (two E W) = D x (x+h) := rfl
  rw [φW, a₄] at a₁
  simp only [φ, B₀e] at a₁
  have a₅ : ε*‖one E q-x‖^2+m*‖T q-h‖^2 ≤ Λ*‖T q-h‖ := by linarith
  have t0 := norm_nonneg (T q-h)
  have a₆ : m*‖T q-h‖ ≤ Λ := by
    by_contra no
    rw [not_le] at no
    rcases t0.eq_or_lt with z | pos
    · rw [← z, mul_zero] at no; linarith
    · nlinarith [mul_nonneg ε0.le (sq_nonneg ‖one E q-x‖)]
  have a₇ : ‖T q-h‖ ≤ r/8 := by
    refine le_of_mul_le_mul_left ?_ m0
    linarith
  have a₈ : ‖one E q-x‖ ≤ r/8 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have : m*(ε*‖one E q-x‖^2) ≤ Λ^2 := by
      have : ε*‖one E q-x‖^2 ≤ Λ*‖T q-h‖ := by nlinarith [mul_nonneg m0.le (sq_nonneg ‖T q-h‖)]
      calc _ ≤ m*(Λ*‖T q-h‖) := mul_le_mul_of_nonneg_left this m0.le
        _ = Λ*(m*‖T q-h‖) := by ring
        _ ≤ Λ*Λ := mul_le_mul_of_nonneg_left a₆ Λ0
        _ = _ := by ring
    have : 64*(m*(ε*‖one E q-x‖^2)) ≤ m*(ε*r^2) := by linarith
    have : (m*ε)*(64*‖one E q-x‖^2) ≤ (m*ε)*r^2 := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  have inn : q ∈ ball W r := by
    rw [mem_ball_iff_norm]
    refine abs_lt_of_sq_lt_sq ?_ r0.le |> (abs_lt.mp ·) |>.2
    rw [pr_sq, map_sub, map_sub]
    have b₁ : ‖two E q-two E W‖ ≤ r/8+r/8 := by
      have : two E q-two E W = (T q-h)+(one E q-x) := by
        simp only [T, _root_.sub_apply, W, two_pr]; abel
      rw [this]; exact (norm_add_le _ _).trans (add_le_add a₇ a₈)
    have b₂ : ‖one E q-one E W‖ ≤ r/8 := a₈
    nlinarith [norm_nonneg (two E q-two E W), norm_nonneg (one E q-one E W)]
  have ab' := Above.of_max (φ := φ) (f := fun z => D (one E z) (two E z))
    ((above_bil p B₀ (one E) x q).add (above_sq m T h q)) (interior_max (f := fun z => D (one E z) (two E z))
      (φ := φ) (isOpen_ball.mem_nhds inn) fun y hy => mq (ball_subset_closedBall hy))
  have tr := vis (one E q) (two E q) _ _ ab'
  have T0 (k : κ) : T (pr (b k) (b k)) = 0 := by simp [T]
  have n₁ (k : κ) : ‖b k‖ = 1 := b.orthonormal.1 k
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply, T0, one_pr, B₀e, n₁, one_pow,
    mul_one, map_zero, smul_zero, add_zero] at tr
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tr
  change 0 ≤ _+N*(2*ε) at tr
  linarith

theorem mirror_term {e j v : E} {A β K ρ δ x y : ℝ} (ne : ‖e‖ = 1) (ρ0 : 0 < ρ) (A0 : 0 ≤ A) (β0 : 0 ≤ β)
    (K0 : 0 ≤ K) (hj : ‖j‖ ≤ δ*ρ) (xy : y^2 ≤ x^2) (hv : ‖v‖^2 ≤ 9) :
    A*((2*ρ)⁻¹*(‖j+x • e‖^2-(ρ^2)⁻¹*(⟪ρ • e, j+x • e⟫*⟪ρ • e, j+x • e⟫)))+(-β*‖j+x • e‖^2+K*‖v‖^2) ≤
      A*(δ^2*ρ/2)-β*(y^2/2-δ^2*ρ^2)+K*9 := by
  have c₁ : (ρ^2)⁻¹*(⟪ρ • e, j+x • e⟫*⟪ρ • e, j+x • e⟫) = ⟪e, j+x • e⟫^2 := by
    rw [real_inner_smul_left]; field_simp
  have c₂ : ‖j+x • e‖^2-⟪e, j+x • e⟫^2 = ‖j‖^2-⟪e, j⟫^2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ne, norm_add_sq_real, norm_smul,
      mul_pow, ne, real_inner_smul_right, real_inner_comm e j, Real.norm_eq_abs, sq_abs]
    ring
  have c₃ : ‖j‖^2 ≤ δ^2*ρ^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hj 2
  have c₄ : y^2/2-δ^2*ρ^2 ≤ ‖j+x • e‖^2 := by
    have h₁ : ‖x • e‖ ≤ ‖j+x • e‖+‖j‖ := by
      calc _ = ‖(j+x • e)-j‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [norm_smul, ne, mul_one, Real.norm_eq_abs, sq_abs] at h₂
    nlinarith [sq_nonneg (‖j+x • e‖-‖j‖)]
  rw [c₁, c₂]
  have d₁ : A*((2*ρ)⁻¹*(‖j‖^2-⟪e, j⟫^2)) ≤ A*(δ^2*ρ/2) := by
    refine mul_le_mul_of_nonneg_left ?_ A0
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ⟪e, j⟫]
  have d₂ := mul_le_mul_of_nonneg_left c₄ β0
  have d₃ := mul_le_mul_of_nonneg_left hv K0
  linarith

theorem mirror_numbers {Λ Λ' δ t c N ρ : ℝ} (hc : c = 1024*N+8) (N0 : 0 ≤ N) (Λ0 : 0 < Λ) (ΛΛ : Λ' ≤ Λ)
    (t0 : 0 < t) (t1 : t ≤ 1/2) (ρn : 0 ≤ ρ) (ρt : ρ ≤ t) (δs : N*(1+c)*δ^2 ≤ 1/4) :
    N*((Λ'+c*Λ*t*t)*(δ^2*ρ/2)+c*Λ*t*(δ^2*ρ^2)+16*Λ*t*9)-c*Λ*t/2 < 0 := by
  have c0 : 0 < c := by rw [hc]; positivity
  have L0 : 0 < Λ*t := by positivity
  have βt : c*Λ*t*t ≤ c*Λ/4 := by
    have : t*t ≤ 1/4 := by nlinarith
    calc c*Λ*t*t = c*Λ*(t*t) := by ring
      _ ≤ c*Λ*(1/4) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h₁ : (Λ'+c*Λ*t*t)*ρ ≤ (Λ+c*Λ/4)*t :=
    (mul_le_mul_of_nonneg_right (by linarith) ρn).trans (mul_le_mul_of_nonneg_left ρt (by positivity))
  have h₂ : c*Λ*t*ρ^2 ≤ c*Λ/4*t := by
    have h : c*Λ*t*ρ^2 ≤ c*Λ*t*t^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρn ρt 2) (by positivity)
    have := mul_le_mul_of_nonneg_right βt t0.le
    linarith
  have h₃ : (Λ'+c*Λ*t*t)*ρ/2+c*Λ*t*ρ^2 ≤ (1+c)*(Λ*t) := by
    have : 0 ≤ c*(Λ*t) := by positivity
    linarith
  have g₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (sq_nonneg δ)) N0
  have g₂ := mul_le_mul_of_nonneg_right δs L0.le
  have g₃ : c*Λ*t = 1024*N*(Λ*t)+8*(Λ*t) := by rw [hc]; ring
  have g₄ : 0 ≤ N*(Λ*t) := by positivity
  have g₅ : N*((Λ'+c*Λ*t*t)*(δ^2*ρ/2)+c*Λ*t*(δ^2*ρ^2)+16*Λ*t*9)-c*Λ*t/2 =
      N*(((Λ'+c*Λ*t*t)*ρ/2+c*Λ*t*ρ^2)*δ^2)+144*(N*(Λ*t))-c*Λ*t/2 := by ring
  rw [g₅]
  linarith

/-- The mirror coupling: the Lipschitz constant at small distances is bounded by
the one at the distance `t`, up to a quadratic error. `σ` is a square root of
the operator. -/
theorem mirror [FiniteDimensional ℝ E] (b : OrthonormalBasis κ ℝ E) {D : E → E → ℝ} {σ : E → E →L[ℝ] E}
    {Λ Λ' δ t c : ℝ} (hc : c = 1024*(Fintype.card κ : ℝ)+8) (Λ0 : 0 < Λ) (Λ'0 : 0 ≤ Λ') (ΛΛ : Λ' ≤ Λ) (t0 : 0 < t)
    (t1 : t ≤ 1/2) (δ1 : δ ≤ 1/2) (δs : (Fintype.card κ : ℝ)*(1+c)*δ^2 ≤ 1/4)
    (cD : ContinuousOn (fun z : WithLp 2 (E × E) => D (one E z) (two E z)) {z | ‖one E z‖ ≤ 1 ∧ ‖two E z‖ ≤ 1})
    (le : ∀ x x', ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → D x x' ≤ Λ*‖x-x'‖)
    (le' : ∀ x x', ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → ‖x-x'‖ = t → D x x' ≤ Λ'*‖x-x'‖)
    (h₁ : ∀ x, ‖x‖ ≤ 1 → ‖σ x-1‖ ≤ δ) (h₂ : ∀ x x', ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → ‖σ x-σ x'‖ ≤ δ*‖x-x'‖)
    (vis : ∀ x x' o, ‖x‖ < 1 → ‖x'‖ < 1 → ‖o‖ = 1 → Vis (fun k => pr (σ x (b k)) (σ x' (b k-(2*⟪o, b k⟫) • o)))
      (fun z => D (one E z) (two E z)) (pr x x')) {x x' : E} (hx : ‖x+x'‖ ≤ 1) (hd : ‖x-x'‖ ≤ t) :
    D x x' ≤ (Λ'+c*Λ*t^2)*‖x-x'‖ := by
  let N : ℝ := Fintype.card κ
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have hc : c = 1024*N+8 := hc
  have δs : N*(1+c)*δ^2 ≤ 1/4 := δs
  let P : WithLp 2 (E × E) →L[ℝ] E := one E+two E
  let T : WithLp 2 (E × E) →L[ℝ] E := one E-two E
  let β := c*Λ*t
  have β0 : 0 < β := by rw [show β = c*Λ*t from rfl, hc]; positivity
  let A := Λ'+β*t
  have A0 : 0 < A := by positivity
  let K := 16*Λ*t
  have K0 : 0 < K := by positivity
  let φ (z : WithLp 2 (E × E)) : ℝ := A*‖T z‖+((-β)*‖T z-0‖^2+K*‖P z-(x+x')‖^2)
  have cφ : Continuous φ := by simp only [φ]; fun_prop
  let S : Set (WithLp 2 (E × E)) := {z | ‖T z‖ ≤ t ∧ ‖P z-(x+x')‖ ≤ 1/4}
  have half (z : WithLp 2 (E × E)) : one E z = (1/2 : ℝ) • (P z+T z) ∧ two E z = (1/2 : ℝ) • (P z-T z) := by
    simp only [P, T, _root_.add_apply, _root_.sub_apply]
    constructor <;> module
  have inB {z : WithLp 2 (E × E)} (hz : z ∈ S) : ‖one E z‖ < 1 ∧ ‖two E z‖ < 1 := by
    have p : ‖P z‖ ≤ 5/4 := by
      calc ‖P z‖ = ‖(P z-(x+x'))+(x+x')‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith [hz.2]
    have := hz.1
    rw [(half z).1, (half z).2, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor
    · linarith [norm_add_le (P z) (T z)]
    · linarith [norm_sub_le (P z) (T z)]
  have cS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le T.continuous.norm continuous_const).inter
        (isClosed_le (P.continuous.sub continuous_const).norm continuous_const)
    · refine (isBounded_iff_forall_norm_le).mpr ⟨2, fun z hz => ?_⟩
      obtain ⟨a₁, a₂⟩ := inB hz
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [pr_sq]
      nlinarith [norm_nonneg (one E z), norm_nonneg (two E z)]
  have x₀ : pr x x' ∈ S := ⟨by simpa [T] using hd, by simp [P]⟩
  obtain ⟨q, hq, mq⟩ := cS.exists_isMaxOn ⟨_, x₀⟩ (f := fun z => D (one E z) (two E z)-φ z)
    ((cD.mono fun z hz => ⟨(inB hz).1.le, (inB hz).2.le⟩).sub cφ.continuousOn)
  suffices D (one E q) (two E q)-φ q ≤ 0 by
    have h := (mq x₀).trans this
    simp only [φ, one_pr, two_pr, T, P, _root_.sub_apply, _root_.add_apply, sub_self, sub_zero, norm_zero] at h
    have : 0 ≤ β*‖x-x'‖^2 := by positivity
    have e : (Λ'+c*Λ*t^2)*‖x-x'‖ = A*‖x-x'‖ := by simp only [A, β]; ring
    rw [e]
    have : D x x'-(A*‖x-x'‖+(-β*‖x-x'‖^2+K*0^2)) ≤ 0 := h
    linarith
  by_contra pos
  rw [not_le] at pos
  obtain ⟨i₁, i₂⟩ := inB hq
  have Tq : T q = one E q-two E q := rfl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖T q‖ := ⟨_, rfl⟩
  have ρt : ρ ≤ t := hρ ▸ hq.1
  have ρn : 0 ≤ ρ := hρ ▸ norm_nonneg _
  have φe : φ q = A*ρ-β*ρ^2+K*‖P q-(x+x')‖^2 := by simp only [φ, sub_zero, ← hρ]; ring
  have up := le _ _ i₁.le i₂.le
  rw [← Tq, ← hρ] at up
  rw [φe] at pos
  have K1 : 0 ≤ K*‖P q-(x+x')‖^2 := by positivity
  have ρpos : 0 < ρ := by
    refine lt_of_le_of_ne ρn fun z => ?_
    rw [← z] at up pos
    linarith
  have ρlt : ρ < t := by
    refine lt_of_le_of_ne ρt fun z => ?_
    have := le' _ _ i₁.le i₂.le (by rw [← Tq, ← hρ, z])
    rw [← Tq, ← hρ, z] at this
    rw [z] at pos
    simp only [A] at pos
    linarith
  have Plt : ‖P q-(x+x')‖ < 1/4 := by
    refine lt_of_le_of_ne hq.2 fun z => ?_
    rw [z] at pos
    have : 0 ≤ A*ρ-β*ρ^2 := by
      have : A*ρ-β*ρ^2 = Λ'*ρ+β*ρ*(t-ρ) := by simp only [A]; ring
      rw [this]
      have := sub_nonneg.mpr ρt
      positivity
    have : Λ*ρ ≤ Λ*t := mul_le_mul_of_nonneg_left ρt Λ0.le
    simp only [K] at pos
    linarith
  have Sn : S ∈ 𝓝 q := by
    have o : IsOpen {z | ‖T z‖ < t ∧ ‖P z-(x+x')‖ < 1/4} := (isOpen_lt T.continuous.norm continuous_const).inter
      (isOpen_lt (P.continuous.sub continuous_const).norm continuous_const)
    exact mem_of_superset (o.mem_nhds ⟨hρ ▸ ρlt, Plt⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have Tne : T q ≠ 0 := norm_pos_iff.mp (hρ ▸ ρpos)
  have ab := Above.of_max (φ := φ) (f := fun z => D (one E z) (two E z))
    (((above_norm T Tne).const_mul A0).add ((above_sq (-β) T 0 q).add (above_sq K P (x+x') q)))
    (interior_max (f := fun z => D (one E z) (two E z)) (φ := φ) Sn fun y hy => mq hy)
  -- the direction of the mirror
  let e : E := ρ⁻¹ • T q
  have ne : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ρn, ← hρ, inv_mul_cancel₀ ρpos.ne']
  have near (v : E) : ‖σ (two E q) v-v‖ ≤ δ*‖v‖ := by
    have := (σ (two E q)-1).le_of_opNorm_le (h₁ _ i₂.le) v
    exact this
  have inj : Function.Injective (σ (two E q)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := near v
    rw [hv, zero_sub, norm_neg] at this
    have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.mp this
  obtain ⟨o', ho'⟩ := (LinearMap.injective_iff_surjective (f := (σ (two E q)).toLinearMap)).mp inj e
  have ho' : σ (two E q) o' = e := ho'
  have o'0 : 0 < ‖o'‖ := norm_pos_iff.mpr fun z => by
    rw [z, map_zero] at ho'
    rw [← ho', norm_zero] at ne
    exact zero_ne_one ne
  let o : E := ‖o'‖⁻¹ • o'
  have no : ‖o‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ o'0.ne']
  let a := ‖o'‖⁻¹
  have so : σ (two E q) o = a • e := by simp only [o, map_smul, ho', a]
  have a1 : 1/2 ≤ a := by
    have h := near o
    rw [so, no, mul_one] at h
    have : ‖o‖ ≤ ‖a • e‖+‖a • e-o‖ := by
      calc ‖o‖ = ‖a • e-(a • e-o)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have ae : ‖a • e‖ = a := by rw [norm_smul, ne, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [ae, no] at this
    linarith
  have tr := vis _ _ o i₁ i₂ no _ _ ab
  let ξ (k : κ) : E := σ (one E q) (b k)
  let ξ' (k : κ) : E := σ (two E q) (b k-(2*⟪o, b k⟫) • o)
  let j (k : κ) : E := σ (one E q) (b k)-σ (two E q) (b k)
  have jb (k : κ) : ‖j k‖ ≤ δ*ρ := by
    have := (σ (one E q)-σ (two E q)).le_of_opNorm_le (h₂ _ _ i₁.le i₂.le) (b k)
    rw [b.orthonormal.1 k, mul_one, ← Tq, ← hρ] at this
    exact this
  have Tk (k : κ) : T (pr (ξ k) (ξ' k)) = j k+(2*⟪o, b k⟫*a) • e := by
    simp only [T, _root_.sub_apply, one_pr, two_pr, ξ, ξ', j, map_sub, map_smul, so, smul_smul]
    abel
  have Pk (k : κ) : ‖P (pr (ξ k) (ξ' k))‖^2 ≤ 9 := by
    have s₁ (v : E) (z : E) (hz : ‖z‖ < 1) : ‖σ z v‖ ≤ 3/2*‖v‖ := by
      have := (σ z-1).le_of_opNorm_le (h₁ _ hz.le) v
      calc ‖σ z v‖ = ‖(σ z-1) v+v‖ := by congr 1; simp
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by nlinarith [norm_nonneg v]
    have rfl' : ‖b k-(2*⟪o, b k⟫) • o‖ = 1 := by
      have : ‖b k-(2*⟪o, b k⟫) • o‖^2 = 1 := by
        rw [norm_sub_sq_real, norm_smul, mul_pow, no, b.orthonormal.1 k, real_inner_smul_right, real_inner_comm,
          Real.norm_eq_abs, sq_abs]
        ring
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    have a₁ := s₁ (b k) _ i₁
    have a₂ := s₁ (b k-(2*⟪o, b k⟫) • o) _ i₂
    rw [b.orthonormal.1 k] at a₁
    rw [rfl'] at a₂
    have e : P (pr (ξ k) (ξ' k)) = ξ k+ξ' k := rfl
    have : ‖ξ k+ξ' k‖ ≤ 3 := (norm_add_le _ _).trans (by simp only [ξ, ξ']; linarith)
    rw [e]
    nlinarith [norm_nonneg (ξ k+ξ' k)]
  have term (k : κ) : A*((2*ρ)⁻¹*(‖T (pr (ξ k) (ξ' k))‖^2-(ρ^2)⁻¹*(⟪T q, T (pr (ξ k) (ξ' k))⟫*
      ⟪T q, T (pr (ξ k) (ξ' k))⟫)))+(-β*‖T (pr (ξ k) (ξ' k))‖^2+K*‖P (pr (ξ k) (ξ' k))‖^2) ≤
        A*(δ^2*ρ/2)-β*(⟪o, b k⟫^2/2-δ^2*ρ^2)+K*9 := by
    have Te : T q = ρ • e := by simp only [e, smul_inv_smul₀ ρpos.ne']
    have h₀ : ⟪o, b k⟫^2 ≤ (2*⟪o, b k⟫*a)^2 := by
      have : (1/2)^2 ≤ a^2 := pow_le_pow_left₀ (by norm_num) a1 2
      nlinarith [sq_nonneg ⟪o, b k⟫]
    rw [Te, Tk]
    exact mirror_term ne ρpos A0.le β0.le K0.le (jb k) h₀ (Pk k)
  have tr' : 0 ≤ ∑ k, (A*(δ^2*ρ/2)-β*(⟪o, b k⟫^2/2-δ^2*ρ^2)+K*9) := by
    refine tr.trans (Finset.sum_le_sum fun k _ => le_trans (le_of_eq ?_) (term k))
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, dot_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, ← hρ, ξ, ξ']
  have parseval : ∑ k, ⟪o, b k⟫^2 = 1 := by
    have := b.sum_sq_norm_inner_left o
    rw [no, one_pow] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have total : ∑ k, (A*(δ^2*ρ/2)-β*(⟪o, b k⟫^2/2-δ^2*ρ^2)+K*9) =
      N*(A*(δ^2*ρ/2)+β*(δ^2*ρ^2)+K*9)-β/2*∑ k, ⟪o, b k⟫^2 := by
    have (k : κ) : A*(δ^2*ρ/2)-β*(⟪o, b k⟫^2/2-δ^2*ρ^2)+K*9 =
        (A*(δ^2*ρ/2)+β*(δ^2*ρ^2)+K*9)-β/2*⟪o, b k⟫^2 := by ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [total, parseval, mul_one] at tr'
  exact absurd tr' (not_le.mpr (mirror_numbers hc N0 Λ0 ΛΛ t0 t1 ρn ρt δs))

/-- If the Lipschitz constant is almost attained by short pairs near one point,
then it is almost attained by short pairs near every point. -/
theorem spread [FiniteDimensional ℝ E] [Nontrivial E] (b : OrthonormalBasis κ ℝ E) {D : E → E → ℝ} {Λ : ℝ}
    (Λ0 : 0 ≤ Λ) (cD : Continuous fun z : WithLp 2 (E × E) => D (one E z) (two E z)) (nn : ∀ y y', 0 ≤ D y y')
    (le : ∀ y y', D y y' ≤ Λ*‖y-y'‖) (lip : ∀ y y' y'', D y y'-D y y'' ≤ Λ*‖y'-y''‖)
    (vis : ∀ y y', Vis (fun k => pr (b k) (b k)) (fun z => D (one E z) (two E z)) (pr y y')) {x₀ : E}
    (at₀ : ∀ r > 0, ∀ ε > 0, ∃ y h, ‖y-x₀‖ < r ∧ h ≠ 0 ∧ ‖h‖ < r ∧ (Λ-ε)*‖h‖ ≤ D y (y+h)) (x : E) :
    ∀ r > 0, ∀ ε > 0, ∃ y h, ‖y-x‖ < r ∧ h ≠ 0 ∧ ‖h‖ < r ∧ (Λ-ε)*‖h‖ ≤ D y (y+h) := by
  let f (h y : E) : ℝ := ‖h‖⁻¹*D y (y+h)
  have f0 (h y) : 0 ≤ f h y := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (nn _ _)
  have fΛ (h y) : f h y ≤ Λ := by
    rcases eq_or_ne h 0 with rfl | ne
    · simpa [f] using Λ0
    · have := le y (y+h)
      rw [sub_add_cancel_left, norm_neg] at this
      simp only [f]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ne)]; linarith
  have cf (h) : Continuous (f h) := by
    have : Continuous fun y : E => pr y (y+h) := by
      unfold pr
      exact (WithLp.prod_continuous_toLp 2 E E).comp (by fun_prop)
    exact continuous_const.mul (cD.comp this)
  have vf (h y) (ne : h ≠ 0) : Vis b (f h) y := fun p B ab => by
    have n : 0 < ‖h‖ := norm_pos_iff.mpr ne
    have ab' := ab.const_mul n
    have e : (fun z => ‖h‖*f h z) = fun z => D z (z+h) := funext fun z => by
      simp only [f]; rw [mul_inv_cancel_left₀ n.ne']
    rw [e] at ab'
    have := Vis.diagonal b Λ0 cD lip vis h y _ _ ab'
    simp only [_root_.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
    exact nonneg_of_mul_nonneg_right this n
  let l (y : E) : Filter (E × E) := 𝓝 y ×ˢ 𝓝[≠] (0 : E)
  have : (𝓝[≠] (0 : E)).NeBot := inferInstance
  have bd (y) : (l y).IsBoundedUnder (· ≤ ·) fun q => f q.2 q.1 :=
    isBoundedUnder_of_eventually_le (a := Λ) (.of_forall fun q => fΛ _ _)
  have cb (y) : (l y).IsCoboundedUnder (· ≤ ·) fun q => f q.2 q.1 :=
    IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun q => f0 _ _))
  let ℓ (y : E) : ℝ := limsup (fun q => f q.2 q.1) (l y)
  have ℓΛ (y) : ℓ y ≤ Λ := limsup_le_of_le (cb y) (.of_forall fun q => fΛ _ _)
  have up (y : E) {c : ℝ} (h : ℓ y < c) : ∀ᶠ q in l y, f q.2 q.1 < c := eventually_lt_of_limsup_lt h (bd y)
  have usc : UpperSemicontinuous ℓ := fun y c hc => by
    obtain ⟨c', h₁, h₂⟩ := exists_between hc
    obtain ⟨P, hP, P', hP', hh⟩ := Filter.eventually_prod_iff.mp (up y h₁)
    filter_upwards [hP.eventually_nhds] with y' hy'
    exact (limsup_le_of_le (cb y') (Filter.eventually_prod_iff.mpr ⟨P, hy', P', hP', fun hx _ hz => (hh hx hz).le⟩)).trans_lt h₂
  have low (y : E) {c : ℝ} (h : c < ℓ y) {r : ℝ} (r0 : 0 < r) :
      ∃ᶠ h in 𝓝[≠] (0 : E), ∃ y' ∈ ball y r, c ≤ f h y' := by
    have fr := frequently_lt_of_lt_limsup (cb y) h
    rw [Filter.frequently_iff] at fr ⊢
    intro U hU
    obtain ⟨⟨y', h'⟩, ⟨m₁, m₂⟩, h₃⟩ := fr (prod_mem_prod (ball_mem_nhds y r0) hU)
    exact ⟨h', m₂, y', m₁, h₃.le⟩
  have vℓ (y : E) : Vis b ℓ y := by
    refine Vis.limit (l := 𝓝[≠] (0 : E)) (f := f) (ξ := fun _ _ => b) (s := 1) one_pos
      (.of_forall fun h => (cf h).continuousOn) (fun y' _ δ δ0 => ?_) (fun δ δ0 r r0 => low y (by linarith) r0)
      (fun ε ε0 => ⟨1, one_pos, .of_forall fun _ _ _ _ => by rw [sub_self, norm_zero]; exact ε0.le⟩)
      (eventually_mem_nhdsWithin.mono fun h hh y' _ => vf h y' hh)
    exact (up y' (lt_add_of_pos_right _ δ0)).mono fun q hq => hq.le
  have top₀ : ℓ x₀ = Λ := by
    refine le_antisymm (ℓΛ _) (le_of_forall_pos_le_add fun ε ε0 => ?_)
    by_contra no
    rw [not_le] at no
    obtain ⟨P, hP, P', hP', hh⟩ := Filter.eventually_prod_iff.mp (up x₀ (c := Λ-ε) (by linarith))
    obtain ⟨r₁, r₁0, h₁⟩ := Metric.eventually_nhds_iff.mp hP
    obtain ⟨r₂, r₂0, h₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP')
    obtain ⟨y, h, a₁, a₂, a₃, a₄⟩ := at₀ (min r₁ r₂) (lt_min r₁0 r₂0) ε ε0
    have := hh (h₁ (by rw [dist_eq_norm]; exact a₁.trans_le (min_le_left _ _)))
      (h₂ (by rw [dist_zero_right]; exact a₃.trans_le (min_le_right _ _)) a₂)
    simp only [f] at this
    rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr a₂)] at this
    linarith
  have top : ℓ x = Λ := by
    refine Vis.strong b (z := x₀) (S := 2*(‖x-x₀‖+1)) (usc.upperSemicontinuousOn _) (fun y _ => vℓ y)
      (fun y _ => ℓΛ y) top₀ x ?_
    rw [mem_ball_iff_norm]; linarith
  intro r r0 ε ε0
  obtain ⟨h, ⟨y, hy, hle⟩, hh⟩ := ((low x (c := Λ-ε) (by rw [top]; linarith) r0).and_eventually
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E) r0)))).exists
  refine ⟨y, h, mem_ball_iff_norm.mp hy, hh.1, by simpa using hh.2, ?_⟩
  simp only [f] at hle
  rw [le_inv_mul_iff₀ (norm_pos_iff.mpr hh.1)] at hle
  linarith

/-- One pair which attains the Lipschitz constant gives a pair at every point. -/
theorem attained [FiniteDimensional ℝ E] (b : OrthonormalBasis κ ℝ E) {D : E → E → ℝ} {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (cD : Continuous fun z : WithLp 2 (E × E) => D (one E z) (two E z))
    (le : ∀ y y', D y y' ≤ Λ*‖y-y'‖) (lip : ∀ y y' y'', D y y'-D y y'' ≤ Λ*‖y'-y''‖)
    (vis : ∀ y y', Vis (fun k => pr (b k) (b k)) (fun z => D (one E z) (two E z)) (pr y y')) {x₀ h : E}
    (at₀ : D x₀ (x₀+h) = Λ*‖h‖) (x : E) : D x (x+h) = Λ*‖h‖ := by
  have c : Continuous fun y : E => D y (y+h) := by
    have : Continuous fun y : E => pr y (y+h) := by
      unfold pr
      exact (WithLp.prod_continuous_toLp 2 E E).comp (by fun_prop)
    exact cD.comp this
  refine Vis.strong b (z := x₀) (S := 2*(‖x-x₀‖+1)) (f := fun y => D y (y+h)) c.continuousOn.upperSemicontinuousOn
    (fun y _ => Vis.diagonal b Λ0 cD lip vis h y) (fun y _ => ?_) at₀ x ?_
  · have := le y (y+h)
    rwa [sub_add_cancel_left, norm_neg] at this
  · rw [mem_ball_iff_norm]; linarith
end Pairs
end HarmonicMaps
