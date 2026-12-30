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

public import LeanK6.SphereIntegrality.HarmonicMaps.Close
public import LeanK6.SphereIntegrality.HarmonicMaps.Hypo
public import LeanK6.SphereIntegrality.HarmonicMaps.Quad

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The volumes of the blocks are smooth

A convex function of a harmonic map is a subsolution in the sense of viscosity
(`HMap.vsub`). Where the values are split along a fixed direct sum, the volumes
of the blocks and their negatives are such functions, so they are smooth
solutions. The theorem `vol_smooth` gives both smoothness
and the vanishing of the Laplacian. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module Hadamard
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {η : Type} [Fintype η] (o : OrthonormalBasis η ℝ E)

theorem VSub.near {A : E → E →L[ℝ] E} {f g : E → ℝ} {x : E} (h : VSub A f x) (e : f =ᶠ[𝓝 x] g) : VSub A g x :=
  fun φ sφ m => h φ sφ (m.congr (e.symm.mono fun z hz => by simp only [hz]))

theorem VSub.sub_const {A : E → E →L[ℝ] E} {f : E → ℝ} {x : E} (h : VSub A f x) (c : ℝ) : VSub A (fun z => f z-c) x :=
  fun φ sφ m => h φ sφ (m.mono fun z hz => by beta_reduce at hz ⊢; linarith)

theorem VSub.smooth {A : E → E →L[ℝ] E} {f : E → ℝ} {x : E} (h : VSub A f x) (s : ContDiffOn ℝ ∞ f (ball 0 1))
    (hx : x ∈ ball (0 : E) 1) : 0 ≤ lapl A f x := by
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  let χ : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  have e : (fun z => χ z*f z) =ᶠ[𝓝 x] f := χ.eventuallyEq_one.mono fun z hz => by
    beta_reduce; rw [hz,Pi.one_apply,one_mul]
  have sm : ContDiff ℝ ∞ fun z => χ z*f z := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ ball x r
    · exact χ.contDiff.contDiffAt.mul (s.contDiffAt (isOpen_ball.mem_nhds (hr hz)))
    · have : (fun z => χ z*f z) =ᶠ[𝓝 z] fun _ => 0 := by
        have : z ∉ tsupport χ := by
          rw [χ.tsupport_eq]; intro q
          exact hz (closedBall_subset_ball (by change r/2 < r; linarith) q)
        exact (notMem_tsupport_iff_eventuallyEq.mp this).mono fun w hw => by beta_reduce; rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  have := h _ sm (Filter.Eventually.mono e fun z hz => by
    beta_reduce at hz ⊢
    rw [hz,e.eq_of_nhds,sub_self,sub_self])
  rwa [Net.lapl_eq e] at this

section Map
variable {Y : Type} [MetricSpace Y] [Hadamard Y] {σ : E → E →L[ℝ] E} {w : E → ℝ} {R : ℝ} {u : E → Y}

theorem test_first {F : Y → ℝ} (h : Test F) : Test fun q : WithLp 2 (Y × Y) => F q.fst := by
  obtain ⟨c,B,hB⟩ := h
  refine ⟨fun x y => c x.fst y.fst,|B|,fun x y => (hB _ _).trans ?_⟩
  refine mul_le_mul (le_abs_self B) ?_ dist_nonneg (abs_nonneg B)
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [prod_sq]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- A convex function of a harmonic map is a subsolution in the sense of viscosity. -/
theorem HMap.vsub (h : HMap μ o σ w R u) {F : Y → ℝ} (hF : Test F) {A : E → E →L[ℝ] E} {x : E} (hx : x ∈ ball (0 : E) R)
    (fr : Frame (A x) fun k => σ x (o k)) : VSub A (fun z => F (u z)) x := by
  intro φ sφ m
  let p := (fderiv ℝ φ x).comp (one E)
  let B := (1/2 : ℝ)•(hess φ x).bilinearComp (one E) (one E)
  have ab : Above (fun z : WithLp 2 (E × E) => φ (one E z)) (pr x x) p B := fun ε ε0 => by
    obtain ⟨ρ,ρ0,hρ⟩ := taylor₂ (sφ.contDiffAt (x := x) |>.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) ε0
    have : ∀ᶠ z : WithLp 2 (E × E) in 𝓝 0, ‖z‖ < ρ := by
      have := ball_mem_nhds (0 : WithLp 2 (E × E)) ρ0
      filter_upwards [this] with z hz using mem_ball_zero_iff.mp hz
    filter_upwards [this] with z hz
    have a := (abs_le.mp (hρ x (mem_ball_self ρ0) (one E z) ((one_le z).trans_lt hz))).2
    have b : ε*‖one E z‖^2 ≤ ε*‖z‖^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (one_le z) 2) ε0.le
    have c : B z z = fderiv ℝ (fderiv ℝ φ) x (one E z) (one E z)/2 := by
      change (1/2 : ℝ)*fderiv ℝ (fderiv ℝ φ) x (one E z) (one E z) = _; ring
    rw [map_add,one_pr,c]
    change _ ≤ φ x+fderiv ℝ φ x (one E z)+_+_
    linarith
  have mx : ∀ᶠ z : WithLp 2 (E × E) in 𝓝 0, F (u (one E (pr x x+z)))-φ (one E (pr x x+z)) ≤ F (u (one E (pr x x)))-φ (one E (pr x x)) := by
    have t : Tendsto (fun z : WithLp 2 (E × E) => one E (pr x x+z)) (𝓝 0) (𝓝 x) := by
      have : Continuous fun z : WithLp 2 (E × E) => one E (pr x x+z) := (one E).continuous.comp (continuous_const.add continuous_id)
      simpa using this.tendsto 0
    exact t.eventually m
  have := h.vis _ (test_first hF) (LinearIsometryEquiv.refl ℝ E) x hx x hx p B (ab.of_max mx)
  have e : ∀ k, B (pr (σ x (o k)) (σ x (LinearIsometryEquiv.refl ℝ E (o k)))) (pr (σ x (o k)) (σ x (LinearIsometryEquiv.refl ℝ E (o k))))
      = 1/2*hess φ x (σ x (o k)) (σ x (o k)) := fun k => rfl
  simp_rw [e] at this
  rw [← Finset.mul_sum,fr.lapl] at this
  linarith

/-- A convex function of a harmonic map which is also, up to a constant, the negative of one is smooth. -/
theorem HMap.pluri (h : HMap μ o σ w R u) (hR : 3 ≤ R) {A : E → E →L[ℝ] E} {Λ : ℝ} (am : Ample A Λ) (S : Solvable A)
    (fr : ∀ x ∈ ball (0 : E) 3, Frame (A x) fun k => σ x (o k)) {F G : Y → ℝ} (hF : Test F) (hG : Test G) {c : ℝ}
    (e : ∀ x ∈ ball (0 : E) 3, F (u x)+G (u x) = c) :
    ContDiffOn ℝ ∞ (fun x => F (u x)) (ball 0 1) ∧ ∀ x ∈ ball (0 : E) 1, lapl A (fun x => F (u x)) x = 0 := by
  have v₁ : ∀ x ∈ ball (0 : E) 3, VSub A (fun x => F (u x)) x := fun x hx =>
    h.vsub μ o hF (ball_subset_ball hR hx) (fr x hx)
  have v₂ : ∀ x ∈ ball (0 : E) 3, VSub A (fun x => -F (u x)) x := fun x hx =>
    ((h.vsub μ o hG (ball_subset_ball hR hx) (fr x hx)).sub_const c).near (by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      linarith [e z hz])
  have sm : ContDiffOn ℝ ∞ (fun x => F (u x)) (ball 0 1) := by
    let χ : ContDiffBump (0 : E) := ⟨3,4,by norm_num,by norm_num⟩
    obtain ⟨_,B,hB⟩ := hF
    obtain ⟨L,L0,hL⟩ := h.lip
    obtain ⟨M,hM⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (n := 1) one_ne_zero
    have lip : ∀ x x', |F (u x)-F (u x')| ≤ |B| * L*‖x-x'‖ := fun x x' => (hB _ _).trans (by
      rw [mul_assoc]; exact mul_le_mul (le_abs_self B) (hL x x') dist_nonneg (abs_nonneg B))
    have lχ : ∀ x x', |χ x-χ x'| ≤ M*‖x-x'‖ := fun x x' => by
      have := hM.dist_le_mul x x'; rwa [Real.dist_eq,dist_eq_norm] at this
    let m := |F (u 0)|+|B| * L*4
    have m0 : 0 ≤ m := by positivity
    have bd : ∀ x ∈ closedBall (0 : E) 4, |F (u x)| ≤ m := fun x hx => by
      have a := lip x 0
      rw [sub_zero] at a
      have b := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity : 0 ≤ |B| * L)
      have := abs_add_le (F (u x)-F (u 0)) (F (u 0))
      rw [sub_add_cancel] at this
      simp only [m]; linarith
    have off : ∀ x, x ∉ closedBall (0 : E) 4 → χ x = 0 := fun x hx => by
      by_contra q
      have : x ∈ ball (0 : E) χ.rOut := by rw [← χ.support_eq]; exact q
      exact hx (ball_subset_closedBall this)
    have k : ∀ x x', x ∈ closedBall (0 : E) 4 → |χ x*F (u x)-χ x'*F (u x')| ≤ (M*m+|B| * L)*‖x-x'‖ := fun x x' hx => by
      have r : χ x*F (u x)-χ x'*F (u x') = (χ x-χ x')*F (u x)+χ x'*(F (u x)-F (u x')) := by ring
      rw [r]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,add_mul]
      refine add_le_add ?_ ?_
      · calc _ ≤ (M*‖x-x'‖)*m := mul_le_mul (lχ x x') (bd x hx) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (lip x x')
    have near : ∀ x ∈ ball (0 : E) 3, (fun x => F (u x)) =ᶠ[𝓝 x] fun x => χ x*F (u x) := fun x hx => by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
    have := visc_smooth am S (f := fun x => χ x*F (u x)) (B := M*m+|B| * L) (m := m) (R := 4) (fun x x' => ?_) (fun x => ?_)
      (fun x hx => by rw [off x hx,zero_mul]) (fun x hx => (v₁ x hx).near (near x hx))
      (fun x hx => (v₂ x hx).near ((near x hx).mono fun z hz => congrArg Neg.neg hz))
    · refine this.congr fun x hx => ?_
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)),one_mul]
    · by_cases hx : x ∈ closedBall (0 : E) 4
      · exact k x x' hx
      · by_cases hx' : x' ∈ closedBall (0 : E) 4
        · rw [abs_sub_comm,norm_sub_rev]; exact k x' x hx'
        · rw [off x hx,off x' hx']; simp only [zero_mul,sub_self,abs_zero]; positivity
    · by_cases hx : x ∈ closedBall (0 : E) 4
      · rw [abs_mul,abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (bd x hx)
      · rw [off x hx,zero_mul,abs_zero]; exact m0
  refine ⟨sm,fun x hx => ?_⟩
  have x3 : x ∈ ball (0 : E) 3 := ball_subset_ball (by norm_num) hx
  have a := (v₁ x x3).smooth sm hx
  have b := (v₂ x x3).smooth sm.neg hx
  rw [lapl_neg ((sm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))] at b
  linarith
end Map

section Blocks
variable {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}
  {σ : E → E →L[ℝ] E} {w : E → ℝ} {R : ℝ} {u : E → Bld K W n}

/-- The volumes of the blocks of a harmonic map are smooth solutions. -/
theorem vol_smooth (h : HMap μ o σ w R u) (hR : 3 ≤ R) {A : E → E →L[ℝ] E} {Λ : ℝ} (am : Ample A Λ) (S : Solvable A)
    (fr : ∀ x ∈ ball (0 : E) 3, Frame (A x) fun k => σ x (o k)) {ι : Type} [Fintype ι] {V : ι → Submodule K W} {κ : ι → ℕ}
    (β : ∀ a, Basis (Fin (κ a)) K (V a)) {c : ℝ} (e : ∀ x ∈ ball (0 : E) 3, ∑ a, bvol β (u x).val a = c) (a : ι) :
    ContDiffOn ℝ ∞ (fun x => bvol β (u x).val a) (ball 0 1) ∧ ∀ x ∈ ball (0 : E) 1, lapl A (fun x => bvol β (u x).val a) x = 0 := by
  classical
  refine h.pluri μ o hR am S fr (F := Bld.vol (β a)) (G := fun x => ∑ b : {b // b ≠ a}, Bld.vol (β b) x) (c := c)
    (test_vol _) (test_sum fun b => test_vol _) fun x hx => ?_
  rw [← e x hx,← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.erase a) (fun b => by simp) fun b => Bld.vol (β b) (u x)).symm
end Blocks
end HarmonicMaps
