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

public import LeanK6.SphereIntegrality.HarmonicMaps.Shrink
public import LeanK6.Rigidity.HarmonicForms.Net
public import LeanK6.Rigidity.HarmonicForms.Metric
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Lipschitz solutions are smooth

A Lipschitz function on a ball which is a solution in the sense of viscosity of
a second order equation with smooth coefficients and without lower order terms
is smooth (`visc_smooth`). It is the uniform limit of smooth functions which
solve the equation with a potential, by the maximum principle. -/
noncomputable section
namespace HarmonicMaps
open Module Metric Set Filter Topology
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

section Solve
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {A : W → W →L[ℝ] W} {Λ : ℝ}

theorem lapl_neg {u : W → ℝ} {x : W} (h : ContDiffAt ℝ 2 u x) : lapl A (fun z => -u z) x = -lapl A u x :=
  Net.lapl_map (V := ℝ) (V' := ℝ) (-ContinuousLinearMap.id ℝ ℝ) (a := A) (u := u) (x := x) h

theorem lapl_sub {u v : W → ℝ} {x : W} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 v x) :
    lapl A (fun z => u z-v z) x = lapl A u x-lapl A v x := by
  have := Net.lapl_add (a := A) h h'.neg
  rw [lapl_neg h'] at this
  simpa only [sub_eq_add_neg] using this

/-- The operator at a maximum. -/
theorem max_quad (am : Ample A Λ) {v : W → ℝ} (sv : ContDiff ℝ 2 v) {y x : W} {c : ℝ}
    (h : IsLocalMax (fun z => v z-c*‖z-y‖^2) x) (c0 : 0 ≤ c) : lapl A v x ≤ 2*c*(finrank ℝ W*(5/4)) := by
  obtain ⟨ξ, hξ⟩ := exists_frame (am.mild.symm x (mem_univ x)) fun v => le_trans (by positivity) (am.mild.low x (mem_univ x) v)
  have each : ∀ k, hess v x (ξ k) (ξ k) ≤ 2*c*‖ξ k‖^2 := by
    intro k
    have t := (twice_line (x := x) sv.contDiffAt (ξ k)).sub ((twice_sq (x-y) (ξ k)).const_smul c)
    have c₁ : ContinuousAt (fun s : ℝ => x+s • ξ k) 0 := by fun_prop
    have c₂ : (fun s : ℝ => x+s • ξ k) 0 = x := by simp
    have h' : ∀ᶠ z in 𝓝 ((fun s : ℝ => x+s • ξ k) 0), v z-c*‖z-y‖^2 ≤ v x-c*‖x-y‖^2 := by rw [c₂]; exact h
    have m := (twice_max t (by
      filter_upwards [c₁.eventually h'] with s hs
      have e : x+s • ξ k-y = x-y+s • ξ k := by abel
      rw [e] at hs
      simpa only [zero_smul, add_zero, smul_eq_mul] using hs)).2
    rw [smul_eq_mul] at m
    linarith
  rw [← hξ.lapl]
  refine (Finset.sum_le_sum fun k _ => each k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hξ.norm_sum (am.mild.up x (mem_univ x))) (by positivity)

theorem below_all {f : W → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (k : ℕ) : ∃ M, 0 ≤ M ∧ Below k univ f M := by
  obtain ⟨M, M1, hM⟩ := exists_below cf.isCompact isOpen_univ (subset_univ _) sf.contDiffOn k
  refine ⟨M, by linarith, fun j hj x _ => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hM j hj x hx
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j h), norm_zero]; linarith

theorem off_ball {f : W → ℝ} {R : ℝ} (h : ∀ x, x ∉ closedBall (0 : W) R → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall _ _) h

/-- The equation with a positive potential which is constant near infinity. -/
theorem solve_potential (am : Ample A Λ) (S : Solvable A) {t η : ℝ} (η0 : 0 < η) (ηt : η ≤ t) {l f : W → ℝ}
    (sl : ContDiff ℝ ∞ l) (sf : ContDiff ℝ ∞ f) {R : ℝ} (lo : ∀ x, x ∉ closedBall (0 : W) R → l x = t)
    (fo : ∀ x, x ∉ closedBall (0 : W) R → f x = 0) (l₁ : ∀ x, η ≤ l x) (l₂ : ∀ x, l x ≤ t) {m : ℝ} (hm : ∀ x, |f x| ≤ m) :
    ∃ v : W → ℝ, ContDiff ℝ ∞ v ∧ (∀ k, ∃ M, Below k univ v M) ∧ (∀ x, lapl A v x = l x*(v x-f x)) ∧ ∀ x, |v x| ≤ m := by
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  have t0 : 0 < t := η0.trans_le ηt
  have m0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  let P (v : W → ℝ) : Prop := ContDiff ℝ ∞ v ∧ (∀ k, ∃ M, Below k univ v M) ∧ ∀ x, |v x| ≤ m
  let g (v : W → ℝ) (x : W) : ℝ := (t-l x)*v x+l x*f x
  have sg {v : W → ℝ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (g v) := ((contDiff_const.sub sl).mul h).add (sl.mul sf)
  have next (v : {v // P v}) : ∃ v' : {v // P v}, Sol A 1 t 1 (g v.1) v'.1 := by
    have co : HasCompactSupport (g v.1) := off_ball (R := R) fun x hx => by simp only [g, lo x hx, fo x hx]; ring
    obtain ⟨v', s', b', e', u'⟩ := S t t0 (g v.1) (sg v.2.1) co
    have le (x) : |g v.1 x| ≤ t*m := by
      refine (abs_add_le _ _).trans ?_
      have h₁ := sub_nonneg.mpr (l₂ x)
      have h₂ := η0.le.trans (l₁ x)
      rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
      have := mul_le_mul_of_nonneg_left (v.2.2.2 x) h₁
      have := mul_le_mul_of_nonneg_left (hm x) h₂
      linarith
    refine ⟨⟨v', s', b', fun x => le_of_mul_le_mul_left (u' _ le x) t0⟩, s', b', fun x => ?_, fun M hM x => ?_⟩
    · simp only [smul_eq_mul, one_mul]; exact e' x
    · rw [one_mul]; exact u' M hM x
  choose nx hnx using next
  let v (j : ℕ) : {v // P v} := Nat.rec ⟨fun _ => 0, contDiff_const, fun k => ⟨_, (below_all contDiff_const (HasCompactSupport.zero) k).choose_spec.2⟩,
    fun x => by simpa using m0⟩ (fun _ v => nx v) j
  have sol (j) : Sol A 1 t 1 (g (v j).1) (v (j+1)).1 := hnx (v j)
  -- all derivatives are bounded
  have cl : HasCompactSupport fun x => t-l x := off_ball (R := R) fun x hx => by rw [lo x hx, sub_self]
  have cf : HasCompactSupport fun x => l x*f x := off_ball (R := R) fun x hx => by rw [fo x hx, mul_zero]
  have bd (k : ℕ) : ∃ M, ∀ j, Below k univ (v j).1 M := by
    induction k with
    | zero => exact ⟨m, fun j => below_zero.mpr fun x _ => (v j).2.2.2 x⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨C, C0, hC⟩ := sol_all (V := ℝ) am one_pos t0 zero_le_one k
      obtain ⟨M₁, M₁0, h₁⟩ := below_all (contDiff_const.sub sl) cl k
      obtain ⟨M₂, M₂0, h₂⟩ := below_all (sl.mul sf) cf k
      have M0 := (hM 0).nonneg (mem_univ 0)
      let T := ContinuousLinearMap.mul ℝ ℝ
      refine ⟨C*(‖T‖*2^k*M₁*M+M₂), fun j => ?_⟩
      cases j with
      | zero =>
        intro i _ x _
        have : iteratedFDeriv ℝ i (fun _ : W => (0 : ℝ)) x = 0 := by simp
        change ‖iteratedFDeriv ℝ i (fun _ : W => (0 : ℝ)) x‖ ≤ _
        rw [this, norm_zero]; positivity
      | succ j =>
        refine hC _ _ (sg (v j).2.1) (sol j) _ ?_
        have ou : IsOpen (univ : Set W) := isOpen_univ
        exact (Below.bilin ou subset_rfl T (contDiff_const.sub sl).contDiffOn (v j).2.1.contDiffOn h₁ (hM j)).add ou subset_rfl
          ((contDiff_const.sub sl).mul (v j).2.1).contDiffOn (sl.mul sf).contDiffOn h₂
  -- the steps become small
  let θ := (t-η)/t
  have θ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ηt) t0.le
  have θ1 : θ < 1 := (div_lt_one t0).mpr (by linarith)
  have dif (j) : ∀ x, |(v (j+1)).1 x-(v j).1 x| ≤ θ^j*(2*m) := by
    induction j with
    | zero =>
      intro x
      rw [pow_zero, one_mul]
      have a := (abs_le.mp ((v (0+1)).2.2.2 x)); have b := (abs_le.mp ((v 0).2.2.2 x))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ j ih =>
      have s₁ := (v (j+1+1)).2.1.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)
      have s₂ := (v (j+1)).2.1.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)
      have rhs (x) : |(t-l x)*((v (j+1)).1 x-(v j).1 x)| ≤ t*(θ^(j+1)*(2*m)) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (l₂ x))]
        have : t*(θ^(j+1)*(2*m)) = (t-η)*(θ^j*(2*m)) := by simp only [θ, pow_succ]; field_simp
        rw [this]
        exact mul_le_mul (by linarith [l₁ x]) (ih x) (abs_nonneg _) (by linarith)
      have e₁ (x) := (sol (j+1)).eq x
      have e₂ (x) := (sol j).eq x
      simp only [smul_eq_mul, one_mul, g] at e₁ e₂
      have symm := fun x => am.mild.symm x (mem_univ x)
      have pos : ∀ x v, 0 ≤ ⟪A x v, v⟫ := fun x v => le_trans (by positivity) (am.mild.low x (mem_univ x) v)
      have up := fun x => am.mild.up x (mem_univ x)
      have one (x) := bounded_max symm pos up t0 (w := fun x => (v (j+1+1)).1 x-(v (j+1)).1 x)
        (h := fun x => (t-l x)*((v (j+1)).1 x-(v j).1 x)) (s₁.sub s₂) (B := 2*m) (fun x => by
          have a := (abs_le.mp ((v (j+1+1)).2.2.2 x)); have b := (abs_le.mp ((v (j+1)).2.2.2 x)); linarith) (fun x => by
          rw [lapl_sub s₁.contDiffAt s₂.contDiffAt]; linarith [e₁ x, e₂ x]) (fun x => (abs_le.mp (rhs x)).2) x
      have two (x) := bounded_max symm pos up t0 (w := fun x => (v (j+1)).1 x-(v (j+1+1)).1 x)
        (h := fun x => -((t-l x)*((v (j+1)).1 x-(v j).1 x))) (s₂.sub s₁) (B := 2*m) (M := t*(θ^(j+1)*(2*m))) (fun x => by
          have a := (abs_le.mp ((v (j+1+1)).2.2.2 x)); have b := (abs_le.mp ((v (j+1)).2.2.2 x)); linarith) (fun x => by
          rw [lapl_sub s₂.contDiffAt s₁.contDiffAt]; linarith [e₁ x, e₂ x]) (fun x => by linarith [(abs_le.mp (rhs x)).1]) x
      intro x
      have a : (v (j+1+1)).1 x-(v (j+1)).1 x ≤ _ := le_of_mul_le_mul_left (one x) t0
      have b : (v (j+1)).1 x-(v (j+1+1)).1 x ≤ _ := le_of_mul_le_mul_left (two x) t0
      exact abs_le.mpr ⟨by linarith, a⟩
  -- the limit
  let 𝒰 := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have ex (x) : ∃ y, |y| ≤ m ∧ Tendsto (fun j => (v j).1 x) 𝒰 (𝓝 y) := exists_lim 𝒰 fun j => (v j).2.2.2 x
  choose y hy ty using ex
  have ls (k) := limit_smooth isOpen_univ 𝒰 k ℝ (fun j => (v j).1) (fun j => (v j).2.1.contDiffOn) bd y fun x _ => ty x
  have sy : ContDiff ℝ ∞ y := contDiff_infty.mpr fun k => contDiffOn_univ.mp (ls k).1
  refine ⟨y, sy, fun k => ?_, fun x => ?_, hy⟩
  · obtain ⟨M, hM⟩ := bd k
    exact ⟨M, fun j hj x hx => le_of_tendsto' ((ls j).2 x hx).norm fun i => hM i j hj x hx⟩
  · have shift (x) : Tendsto (fun j => (v (j+1)).1 x) 𝒰 (𝓝 (y x)) := by
      have dz : Tendsto (fun j => (v (j+1)).1 x-(v j).1 x) 𝒰 (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const (2*m)).mono_left h𝒰
        rw [zero_mul] at this
        exact squeeze_zero_norm (fun j => dif j x) this
      simpa using dz.add (ty x)
    have ls' := (limit_smooth isOpen_univ 𝒰 2 ℝ (fun j => (v (j+1)).1) (fun j => (v (j+1)).2.1.contDiffOn)
      (fun k => (bd k).imp fun M hM j => hM (j+1)) y fun x _ => shift x).2 x (mem_univ x)
    have tl : Tendsto (fun j => lapl A (v (j+1)).1 x) 𝒰 (𝓝 (lapl A y x)) := by
      change Tendsto (fun j => ∑ i, hess (v (j+1)).1 x (A x (stdOrthonormalBasis ℝ W i)) (stdOrthonormalBasis ℝ W i)) 𝒰
        (𝓝 (∑ i, hess y x (A x (stdOrthonormalBasis ℝ W i)) (stdOrthonormalBasis ℝ W i)))
      refine tendsto_finsetSum _ fun i _ => ?_
      simp only [hess_iterated]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => W) ℝ
        ![A x (stdOrthonormalBasis ℝ W i), stdOrthonormalBasis ℝ W i]).continuous.tendsto _).comp ls'
    have e (j) : lapl A (v (j+1)).1 x = t*(v (j+1)).1 x-((t-l x)*(v j).1 x+l x*f x) := by
      have := (sol j).eq x
      simp only [smul_eq_mul, one_mul, g] at this
      linarith
    simp only [e] at tl
    have tr := ((shift x).const_mul t).sub (((ty x).const_mul (t-l x)).add_const (l x*f x))
    rw [tendsto_nhds_unique tl tr]; ring

/-- A subsolution in the sense of viscosity. -/
def VSub (A : W → W →L[ℝ] W) (f : W → ℝ) (x : W) : Prop :=
  ∀ φ : W → ℝ, ContDiff ℝ ∞ φ → IsLocalMax (fun z => f z-φ z) x → 0 ≤ lapl A φ x

/-- The bound where the potential is large. -/
theorem far_upper (am : Ample A Λ) {v g f l : W → ℝ} (sv : ContDiff ℝ 2 v) {t ε B c m : ℝ}
    (eq : ∀ x, lapl A v x = l x*(v x-g x)) (bv : ∀ x, |v x| ≤ m) (bf : ∀ x, |f x| ≤ m) (hg : ∀ x, g x ≤ f x+ε)
    (lip : ∀ x x', |f x-f x'| ≤ B*‖x-x'‖) (lt : ∀ x, 5/2 < ‖x‖ → l x = t) (t0 : 0 < t) (c0 : 0 < c) (c₁ : B^2 ≤ 4*ε*c)
    (c₂ : 32*m ≤ c) (c₃ : 2*c*(finrank ℝ W*(5/4)) ≤ ε*t) {y : W} (hy : 11/4 ≤ ‖y‖) (ε0 : 0 < ε) : v y ≤ f y+3*ε := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans (bv 0)
  let Φ (z : W) := v z-c*‖z-y‖^2
  have cΦ : Continuous Φ := by have := sv.continuous; fun_prop
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall y 1).exists_isMaxOn ⟨y, mem_closedBall_self zero_le_one⟩ cΦ.continuousOn
  have yy : Φ y = v y := by simp [Φ]
  have all (z) : Φ z ≤ Φ x := by
    by_cases hz : z ∈ closedBall y 1
    · exact hx hz
    · refine le_trans ?_ (hx (mem_closedBall_self zero_le_one))
      rw [mem_closedBall_iff_norm, not_le] at hz
      rw [yy]
      have a := (abs_le.mp (bv z)).2; have b := (abs_le.mp (bv y)).1
      have : c*1 ≤ c*‖z-y‖^2 := mul_le_mul_of_nonneg_left (by nlinarith) c0.le
      simp only [Φ]; linarith
  have h := all y
  rw [yy] at h
  by_cases nx : 5/2 < ‖x‖
  · have q := (max_quad am sv (x := x) (y := y) (c := c) (Eventually.of_forall all) c0.le).trans c₃
    rw [eq, lt x nx, mul_comm ε] at q
    have q := le_of_mul_le_mul_left q t0
    have li := (abs_le.mp (lip x y)).2
    have sq : B*‖x-y‖ ≤ ε+c*‖x-y‖^2 := by
      have : 0 ≤ (2*c*‖x-y‖-B)^2 := sq_nonneg _
      have : 0 ≤ 4*c*(ε+c*‖x-y‖^2-B*‖x-y‖) := by nlinarith
      linarith [nonneg_of_mul_nonneg_right this (by positivity)]
    simp only [Φ] at h
    linarith [hg x]
  · have d : 1/4 ≤ ‖x-y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    have : c*(1/16) ≤ c*‖x-y‖^2 := mul_le_mul_of_nonneg_left (by nlinarith) c0.le
    have a := (abs_le.mp (bv x)).2; have b := (abs_le.mp (bf y)).1
    simp only [Φ] at h
    linarith

/-- The bound near the centre, where the function is a solution. -/
theorem near_upper {v g f l : W → ℝ} (sv : ContDiff ℝ ∞ v) {ε : ℝ} (cf : Continuous f) (eq : ∀ x, lapl A v x = l x*(v x-g x))
    (l0 : ∀ x, 0 < l x) (hg : ∀ x, g x ≤ f x+ε) (h : ∀ x ∈ ball (0 : W) 3, VSub A (fun z => -f z) x) (ε0 : 0 < ε)
    (far : ∀ y : W, 11/4 ≤ ‖y‖ → v y ≤ f y+3*ε) (y : W) : v y ≤ f y+3*ε := by
  by_cases hy : 11/4 ≤ ‖y‖
  · exact far y hy
  obtain ⟨x, mx, hx⟩ := (isCompact_closedBall (0 : W) (11/4)).exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩
    ((sv.continuous.sub cf).continuousOn)
  have k : v y-f y ≤ v x-f x := hx (mem_closedBall_zero_iff.mpr (not_le.mp hy).le)
  rw [mem_closedBall_zero_iff] at mx
  rcases mx.eq_or_lt with e | lt
  · linarith [far x e.ge]
  have q := h x (mem_ball_zero_iff.mpr (by linarith)) (fun z => -v z) sv.neg (by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr lt)] with z hz
    have : v z-f z ≤ v x-f x := hx (ball_subset_closedBall hz)
    linarith)
  rw [lapl_neg (sv.contDiffAt.of_le (by norm_num)), eq] at q
  have := nonpos_of_mul_nonpos_right (by linarith : l x*(v x-g x) ≤ 0) (l0 x)
  linarith [hg x]

/-- A Lipschitz solution is a uniform limit of smooth functions with a small right side. -/
theorem visc_approx (am : Ample A Λ) (S : Solvable A) {f : W → ℝ} {B m R : ℝ} (lip : ∀ x x', |f x-f x'| ≤ B*‖x-x'‖)
    (bf : ∀ x, |f x| ≤ m) (fo : ∀ x, x ∉ closedBall (0 : W) R → f x = 0) (h : ∀ x ∈ ball (0 : W) 3, VSub A f x)
    (h' : ∀ x ∈ ball (0 : W) 3, VSub A (fun z => -f z) x) (N : ℕ) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ v : W → ℝ, ContDiff ℝ ∞ v ∧ (∀ k, ∃ M, Below k univ v M) ∧ (∀ x, |v x| ≤ m+1) ∧ (∀ x, |v x-f x| ≤ 3*ε) ∧
      ∃ (η : ℝ) (g : W → ℝ), 0 < η ∧ η ≤ 1 ∧ ContDiff ℝ ∞ g ∧ Below N univ g η⁻¹ ∧
        ∀ x ∈ ball (0 : W) 2, lapl A v x = η*(v x-g x) := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans (bf 0)
  have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |B|) fun x y => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
    exact (lip x y).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))).continuous
  obtain ⟨g, sg, ag, og⟩ := cf.exists_contDiff_approx ⊤ (ε := fun _ => ε) continuous_const fun _ => ε0
  have ag (x) : |g x-f x| ≤ ε := by have := (ag x).le; rwa [Real.dist_eq] at this
  have go (x) (hx : x ∉ closedBall (0 : W) R) : g x = 0 := by
    by_contra ne
    exact (og ne) (fo x hx)
  have bg (x) : |g x| ≤ m+1 := by
    have a := abs_le.mp (ag x); have b := abs_le.mp (bf x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨M, M0, hM⟩ := below_all sg (off_ball go) N
  let η : ℝ := (M+1)⁻¹
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let c : ℝ := B^2/(4*ε)+32*(m+1)
  have c0 : 0 < c := by positivity
  let D : ℝ := 2*c*(finrank ℝ W*(5/4))
  have D0 : 0 ≤ D := by positivity
  let t : ℝ := 1+D/ε
  have t1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  let χ : ContDiffBump (0 : W) := ⟨2, 5/2, by norm_num, by norm_num⟩
  let l (x : W) : ℝ := t-(t-η)*χ x
  have sl : ContDiff ℝ ∞ l := contDiff_const.sub (contDiff_const.mul χ.contDiff)
  have lt (x) (hx : 5/2 < ‖x‖) : l x = t := by
    simp only [l]
    rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le), mul_zero, sub_zero]
  have tη : η ≤ t := η1.trans t1
  have l₁ (x) : η ≤ l x := by
    have := mul_le_mul_of_nonneg_left (χ.le_one (x := x)) (sub_nonneg.mpr tη)
    simp only [l]; linarith
  have l₂ (x) : l x ≤ t := by
    have := mul_nonneg (sub_nonneg.mpr tη) (χ.nonneg (x := x))
    simp only [l]; linarith
  let R' := max R (5/2)
  have out {x : W} (hx : x ∉ closedBall (0 : W) R') : x ∉ closedBall (0 : W) R ∧ 5/2 < ‖x‖ := by
    rw [mem_closedBall_zero_iff, not_le] at hx ⊢
    exact max_lt_iff.mp hx
  obtain ⟨v, sv, bdv, eq, bv⟩ := solve_potential am S η0 tη sl sg (R := R') (fun x hx => lt x (out hx).2)
    (fun x hx => go x (out hx).1) l₁ l₂ bg
  have c₁ : B^2 ≤ 4*ε*c := by
    have : 4*ε*c = B^2+4*ε*(32*(m+1)) := by simp only [c]; field_simp
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  have c₂ : 32*(m+1) ≤ c := le_add_of_nonneg_left (by positivity)
  have c₃ : D ≤ ε*t := by
    have : ε*t = ε+D := by simp only [t]; field_simp
    rw [this]; linarith
  have t0 : 0 < t := by linarith
  have l0 (x) : 0 < l x := η0.trans_le (l₁ x)
  have sv₂ : ContDiff ℝ 2 v := sv.of_le (by norm_num)
  have up := near_upper sv cf eq l0 (fun x => by linarith [(abs_le.mp (ag x)).2]) h' ε0 fun y hy =>
    far_upper am sv₂ eq bv (fun x => (bf x).trans (by linarith)) (fun x => by linarith [(abs_le.mp (ag x)).2]) lip lt t0 c0 c₁ c₂ c₃ hy ε0
  have eq' (x) : lapl A (fun z => -v z) x = l x*(-v x- -g x) := by rw [lapl_neg sv₂.contDiffAt, eq]; ring
  have low := near_upper (f := fun z => -f z) (g := fun z => -g z) sv.neg cf.neg eq' l0
    (fun x => by linarith [(abs_le.mp (ag x)).1]) (by simpa only [neg_neg] using h) ε0 fun y hy =>
    far_upper am sv₂.neg eq' (fun x => by rw [abs_neg]; exact bv x) (fun x => by rw [abs_neg]; exact (bf x).trans (by linarith))
      (fun x => by linarith [(abs_le.mp (ag x)).1]) (fun x x' => by
        rw [show -f x- -f x' = -(f x-f x') by ring, abs_neg]; exact lip x x') lt t0 c0 c₁ c₂ c₃ hy ε0
  refine ⟨v, sv, bdv, bv, fun x => abs_le.mpr ⟨by linarith [low x], by linarith [up x]⟩, η, g, η0, η1, sg,
    hM.mono le_rfl subset_rfl (by simp only [η, inv_inv]; linarith), fun x hx => ?_⟩
  rw [eq]
  have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  simp only [l, this]; ring

/-- A Lipschitz solution in the sense of viscosity is smooth. -/
theorem visc_smooth (am : Ample A Λ) (S : Solvable A) {f : W → ℝ} {B m R : ℝ} (lip : ∀ x x', |f x-f x'| ≤ B*‖x-x'‖)
    (bf : ∀ x, |f x| ≤ m) (fo : ∀ x, x ∉ closedBall (0 : W) R → f x = 0) (h : ∀ x ∈ ball (0 : W) 3, VSub A f x)
    (h' : ∀ x ∈ ball (0 : W) 3, VSub A (fun z => -f z) x) : ContDiffOn ℝ ∞ f (ball 0 1) := by
  have ε0 (n : ℕ) : 0 < ((n : ℝ)+1)⁻¹ := by positivity
  have ε1 (n : ℕ) : ((n : ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  choose v sv bd bv near η g η0 η1 sg bg eq using fun n : ℕ => visc_approx am S lip bf fo h h' n (ε0 n) (ε1 n)
  let r (k : ℕ) : ℝ := 1+(1/2)^k
  have r2 (k) : r k ≤ 2 := by
    have : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [r]; linarith
  have key (k : ℕ) : ∃ M, ∀ n, Below k (ball 0 (r k)) (v n) M := by
    induction k with
    | zero => exact ⟨m+1, fun n => below_zero.mpr fun x _ => bv n x⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      have M0 := (hM 0).nonneg (mem_ball_self (by positivity : 0 < r k))
      have d0 : (0 : ℝ) < (1/2)^(k+1) := by positivity
      obtain ⟨C, C0, hC⟩ := interior_ball am k (R := r (k+1)) (d := (1/2)^(k+1)) (by positivity) d0
        (pow_le_one₀ (by norm_num) (by norm_num))
      have rr : r (k+1)+(1/2)^(k+1) = r k := by simp only [r, pow_succ]; ring
      rw [rr] at hC
      choose Q hQ using fun n => bd n (k+1)
      have Q0 (n) := (hQ n).nonneg (mem_univ 0)
      have late (n) (hn : k ≤ n) : Below (k+1) (ball 0 (r (k+1))) (v n) (M+1+C*M) := by
        refine hC ℝ (v n) (sv n) (bd n (k+1)) _ _ ?_ (hM n)
        have ou : IsOpen (ball (0 : W) (r k)) := isOpen_ball
        have a := ((hM n).sub ou subset_rfl (sv n).contDiffOn (sg n).contDiffOn ((bg n).mono hn (subset_univ _) le_rfl))
        have b := (a.smul ou subset_rfl (η n) ((sv n).contDiffOn.sub (sg n).contDiffOn)).congr ou subset_rfl
          (g := lapl A (v n)) fun x hx => eq n x (ball_subset_ball (r2 k) hx)
        refine b.mono le_rfl subset_rfl ?_
        rw [abs_of_pos (η0 n), mul_add, mul_inv_cancel₀ (η0 n).ne']
        linarith [mul_le_of_le_one_left M0 (η1 n)]
      refine ⟨M+1+C*M+∑ n ∈ Finset.range k, Q n, fun n => ?_⟩
      have s0 : 0 ≤ ∑ n ∈ Finset.range k, Q n := Finset.sum_nonneg fun n _ => Q0 n
      by_cases hn : k ≤ n
      · exact (late n hn).mono le_rfl subset_rfl (by linarith)
      · refine (hQ n).mono le_rfl (subset_univ _) ?_
        have := Finset.single_le_sum (f := Q) (fun n _ => Q0 n) (Finset.mem_range.mpr (not_le.mp hn))
        have : 0 ≤ C*M := by positivity
        linarith
  have r1 (k) : ball (0 : W) 1 ⊆ ball 0 (r k) := ball_subset_ball (le_add_of_nonneg_right (by positivity))
  let 𝒰 := hyperfilter ℕ
  have lim (x : W) : Tendsto (fun n => v n x) 𝒰 (𝓝 (f x)) := by
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun n : ℕ => 3*((n : ℝ)+1)⁻¹) atTop (𝓝 (3*0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 3
    rw [mul_zero] at z
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => near n x) z
  exact contDiffOn_infty.mpr fun k => (limit_smooth isOpen_ball 𝒰 k ℝ v (fun n => (sv n).contDiffOn)
    (fun k => (key k).imp fun M hM n => (hM n).mono le_rfl (r1 k) le_rfl) f fun x _ => lim x).1
end Solve
end HarmonicMaps
