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

public import LeanK6.SphereIntegrality.HarmonicMaps.Unit

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The kernel in the chart at a point -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale) [MeasurableSpace A.E] [BorelSpace A.E]

/-- The small chart at a point. -/
def Scl (p : X) (z : A.E) : X := A.c p (s.δ p • z)

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem scl_zero (p : X) : Scl s p 0 = p := by rw [Scl, smul_zero, A.centre]

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem scl_inj (p : X) [Subsingleton (A.chart p).G] {z z' : A.E} (hz : z ∈ ball (0 : A.E) 4) (hz' : z' ∈ ball (0 : A.E) 4) (h : Scl s p z = Scl s p z') : z = z' :=
  smul_right_injective _ (s.pos p).ne' (A.inj p (s.mem (by norm_num) hz) (s.mem (by norm_num) hz') h)

omit [MeasurableSpace A.E] [BorelSpace A.E] in
/-- The change of the small charts. -/
theorem scl_change (p q : X) (g : Γ) {x y : A.E} (hx : x ∈ ball (0 : A.E) 4) (hy : y ∈ ball (0 : A.E) 4)
    (h : Scl s q y = g • Scl s p x) : ∃ (φ : A.E → A.E) (V : Set A.E), IsOpen V ∧ y ∈ V ∧ V ⊆ ball 0 4 ∧ φ y = x ∧
      ContDiffOn ℝ ∞ φ V ∧ MapsTo φ V (ball 0 4) ∧ (∀ z ∈ V, Scl s q z = g • Scl s p (φ z)) ∧
      ∀ z ∈ V, s.metric p (φ z) = fderiv ℝ φ z*(s.metric q z*ContinuousLinearMap.adjoint (fderiv ℝ φ z)) := by
  obtain ⟨φ, V, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := s.form_change (K := A)
    { val := fun _ _ => 0
      smooth := fun _ => contDiffOn_const
      law := fun _ _ _ _ _ _ _ _ _ => (ContinuousLinearMap.zero_comp _).symm } p q g hx hy h
  exact ⟨φ, V, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun z hz => (h₈ z hz).1⟩

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem change_det {S b T : A.E →L[ℝ] A.E} (e : b = T*(S*ContinuousLinearMap.adjoint T)) (h : b.det ≠ 0) : T.det ≠ 0 := fun z => by
  rw [e, det_mul', z, zero_mul] at h
  exact h rfl

omit [MeasurableSpace A.E] [BorelSpace A.E] in
/-- The length does not depend on the chart. -/
theorem change_length {p q : X} {z z' : A.E} (hz : z ∈ ball (0 : A.E) 4) (hz' : z' ∈ ball (0 : A.E) 4) {T : A.E →L[ℝ] A.E}
    (e : s.metric p z' = T*(s.metric q z*ContinuousLinearMap.adjoint T)) (v : A.E) :
    ⟪Bm s p z' (T v), T v⟫ = ⟪Bm s q z v, v⟫ := by
  have d := change_det e (s.metric_det hz')
  have inj : Function.Injective T := by
    have : IsUnit T.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d)
    exact ((Module.End.isUnit_iff _).mp this).injective
  set w := Bm s p z' (T v)
  have h₁ : s.metric p z' w = T v := Bm_right s p hz' _
  rw [e] at h₁
  have h₂ : s.metric q z (ContinuousLinearMap.adjoint T w) = v := inj h₁
  have h₃ : ContinuousLinearMap.adjoint T w = Bm s q z v := by rw [← h₂, Bm_left s q hz]
  rw [← h₃, ContinuousLinearMap.adjoint_inner_left]

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem heat_support {h : ℝ} (h0 : 0 < h) {i : s.net.ι} {c : ℝ} (c0 : 0 < c)
    (low : ∀ z ∈ closedBall (0 : A.E) 3, ∀ v, c*‖v‖^2 ≤ ⟪Bm s (s.centre i) z v, v⟫) {z z' : A.E} (hne : (heat s h).F i z z' ≠ 0) :
    ‖z'-z‖ ≤ h*√(800/c) := by
  have a₁ : z ∈ closedBall (0 : A.E) 3 := by by_contra no; exact hne ((heat s h).off i z z' no)
  have a₂ : z' ∈ closedBall (0 : A.E) 3 := by by_contra no; exact hne ((heat s h).off' i z z' no)
  set v := h⁻¹ • (z'-z) with hv
  have b₁ := low z a₁ v
  have b₂ := low z' a₂ v
  have : ⟪(1/2 : ℝ) • (Bm s (s.centre i) z+Bm s (s.centre i) z') v, v⟫ < 800 := by
    by_contra no
    refine hne ?_
    change amp s.net i z*amp s.net i z'*bell _ = 0
    rw [bell_zero (not_lt.mp no), mul_zero]
  rw [real_inner_smul_left, add_apply, inner_add_left] at this
  have n : ‖v‖ ≤ √(800/c) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ c0]; linarith
  rw [hv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0] at n
  exact n

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem scl_law (p q : X) (g : Γ) {φ : A.E → A.E} {V : Set A.E} (oV : IsOpen V)
    (v4 : V ⊆ ball 0 4) (sm : ContDiffOn ℝ ∞ φ V) (m : MapsTo φ V (ball 0 4))
    (e : ∀ z ∈ V, Scl s q z = g • Scl s p (φ z)) (y : A.E) (hy : y ∈ V) :
    s.metric p (φ y) = fderiv ℝ φ y*(s.metric q y*ContinuousLinearMap.adjoint (fderiv ℝ φ y)) := by
  obtain ⟨β,U,oU,xU,_,βx,k,_,w,_⟩ := scl_change s q p g⁻¹ (v4 hy) (m hy)
    (by rw [e _ hy,inv_smul_smul])
  have b : Tendsto β (𝓝 (φ y)) (𝓝 y) := by
    simpa only [βx] using (k.continuousOn.continuousAt (oU.mem_nhds xU)).tendsto
  have d := sm.contDiffAt (oV.mem_nhds hy)
  have freq : ∃ᶠ z in 𝓝 y, ClearAt (Scl s p) (φ z) := by
    apply (s.rotations p).regular_image (m hy) d.continuousAt b
    filter_upwards [oU.mem_nhds xU,b.eventually (oV.mem_nhds hy)] with z hz h
    exact (show Scl s p (φ (β z)) = Scl s p z from by rw [w z hz,e _ h,inv_smul_smul])
  have t := d.continuousAt_fderiv (by simp)
  have a := (s.metric_smooth p).continuousOn.continuousAt (isOpen_ball.mem_nhds (m hy))
  have c := (s.metric_smooth q).continuousOn.continuousAt (isOpen_ball.mem_nhds (v4 hy))
  refine close_eq (a.comp d.continuousAt)
    (t.mul (c.mul (ContinuousLinearMap.adjoint.continuous.continuousAt.comp t))) ?_
  apply (freq.and_eventually (oV.mem_nhds hy)).mono
  rintro z ⟨clear,hz⟩
  obtain ⟨ψ,N,oN,zN,_,ψz,dψ,_,u,law⟩ :=
    scl_change s p q g (m hz) (v4 hz) (e z hz)
  have same : φ =ᶠ[𝓝 z] ψ := by
    apply clear.germ (sm.continuousOn.continuousAt (oV.mem_nhds hz))
      (dψ.continuousOn.continuousAt (oN.mem_nhds zN)) ψz
    filter_upwards [oV.mem_nhds hz,oN.mem_nhds zN] with v h₁ h₂
    exact MulAction.injective g ((e v h₁).symm.trans (u v h₂))
  have j := law z zN
  rw [ψz,← same.fderiv_eq] at j
  exact j

theorem local_change {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {φ : W → W} (h : ContDiffAt ℝ ∞ φ 0) (d : (fderiv ℝ φ 0).det ≠ 0) :
    ∃ U : Set W, IsOpen U ∧ 0 ∈ U ∧ InjOn φ U ∧ ∀ r : ℝ, 0 < r → φ '' ball 0 r ∈ 𝓝 (φ 0) := by
  have b : Function.Bijective (fderiv ℝ φ 0).toLinearMap :=
    (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d))
  let L := (LinearEquiv.ofBijective _ b).toContinuousLinearEquiv
  have dh : HasFDerivAt φ L.toContinuousLinearMap 0 := (h.differentiableAt (by simp)).hasFDerivAt
  have st := h.hasStrictFDerivAt dh (by simp)
  obtain ⟨U,sub,op,m⟩ := _root_.mem_nhds_iff.mp st.eventually_left_inverse
  refine ⟨U,op,m,?_,?_⟩
  · intro x hx y hy e
    exact (sub hx).symm.trans ((congrArg (st.localInverse φ L 0) e).trans (sub hy))
  intro r hr
  rw [← st.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (ball_mem_nhds _ hr)


/-- The local form of the kernel at a point. -/
structure Germ (p : X) (θ : A.E → ℝ) (T : ℝ → (X → ℝ) → A.E → ℝ) where
  r : ℝ
  h₀ : ℝ
  R : ℝ
  G : ℝ × A.E × A.E → ℝ
  r0 : 0 < r
  h0 : 0 < h₀
  R0 : 0 < R
  small : r+h₀*R ≤ 1
  smooth : ContDiffOn ℝ ∞ G (Ioo (-h₀) h₀ ×ˢ ball 0 r ×ˢ univ)
  zero : ∀ h z s, R ≤ ‖s‖ → G (h, z, s) = 0
  nonneg : ∀ h ∈ Ioo (-h₀) h₀, ∀ z ∈ ball (0 : A.E) r, ∀ s, 0 ≤ G (h, z, s)
  centre : ∀ z ∈ ball (0 : A.E) r, ∀ v, G (0, z, v) = θ z*(bell ⟪Bm s p z v, v⟫*dens (s.metric p z))
  symm : ∀ h, 0 < h → h < h₀ → ∀ z ∈ ball (0 : A.E) r, ∀ v, z+h • v ∈ ball (0 : A.E) r →
    dens (s.metric p z)*G (h, z, v) = dens (s.metric p (z+h • v))*G (h, z+h • v, -v)
  eq : ∀ h, 0 < h → h < h₀ → ∀ z ∈ ball (0 : A.E) r, ∀ f, Cts s.net f →
    T h f z = h^finrank ℝ A.E*∫ v, G (h, z, v)*f (Scl s p (z+h • v))

/-- The part of the operator for one element of the group. -/
def part₁ (i : s.net.ι) (g : Γ) (h : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  s.net.ext i ((heat s h).seg (cur s) i fun z' => f (g • s.net.c i z')) (g⁻¹ • x)

theorem germ_single (p : X) (i : s.net.ι) (g : Γ) {φ : A.E → A.E} {V : Set A.E}
    (oV : IsOpen V) (V0 : 0 ∈ V) (V4 : V ⊆ ball 0 4)
    (sφ : ContDiffOn ℝ ∞ φ V) (mφ : MapsTo φ V (ball 0 4))
    (eφ : ∀ z ∈ V, Scl s p z = g • Scl s (s.centre i) (φ z)) :
    Nonempty (Germ s p (fun z => amp s.net i (φ z)^2)
      (fun h f z => (heat s h).seg (cur s) i (fun w => f (g • s.net.c i w)) (φ z))) := by
  have law := scl_law s (s.centre i) p g oV V4 sφ mφ eφ
  let x₀ := φ 0
  have φ0 : φ 0 = x₀ := rfl
  obtain ⟨c, c0, low⟩ := Bm_low s i
  have dT (z : A.E) (hz : z ∈ V) : (fderiv ℝ φ z).det ≠ 0 := change_det (law z hz) (s.metric_det (mφ hz))
  obtain ⟨κ, κ0, hκ⟩ := (fderiv ℝ φ 0).toLinearMap.exists_antilipschitzWith (by
    have : IsUnit (fderiv ℝ φ 0).toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (dT 0 V0))
    exact LinearMap.ker_eq_bot.mpr ((Module.End.isUnit_iff _).mp this).injective)
  have κ0' : (0 : ℝ) < κ := κ0
  have hL (v : A.E) : (κ : ℝ)⁻¹*‖v‖ ≤ ‖fderiv ℝ φ 0 v‖ := by
    rw [inv_mul_le_iff₀ κ0']
    simpa using hκ.le_mul_dist v 0
  have sD : ContDiffOn ℝ ∞ (fun z => dens (s.metric p z)) V := fun z hz =>
    ((dens_smooth (s.metric_det (V4 hz))).comp z ((s.metric_smooth p).contDiffAt (isOpen_ball.mem_nhds (V4 hz)))).contDiffWithinAt
  obtain ⟨J,oJ,mJ,one,nb⟩ := local_change (sφ.contDiffAt (oV.mem_nhds V0)) (dT 0 V0)
  obtain ⟨r₁,R,r₁0,R0,incl,shape⟩ := exists_shape (oV.inter oJ) ⟨V0,mJ⟩
    (sφ.mono inter_subset_left) (mφ.mono_left inter_subset_left) (inv_pos.mpr κ0') hL
    (amp_smooth s.net i) (amp_nonneg s.net i) (fun z hz => amp_off s.net i hz)
    (Bm_smooth s (s.centre i)) c0 low (sD.mono inter_subset_left)
    fun z hz => (dens_pos (s.metric_det (V4 hz.1))).le
  have r₁V : ball (0 : A.E) r₁ ⊆ V := incl.trans inter_subset_left
  have inj := one.mono (incl.trans inter_subset_right)
  -- the image of the chart contains a ball
  obtain ⟨ρ, ρ0, onto⟩ := Metric.mem_nhds_iff.mp (nb r₁ r₁0)
  have cφ : ContinuousAt φ 0 := sφ.continuousOn.continuousAt (oV.mem_nhds V0)
  obtain ⟨r₂, r₂0, hr₂⟩ := Metric.mem_nhds_iff.mp (cφ (by rw [φ0]; exact ball_mem_nhds _ (half_pos ρ0)))
  let r := min (min (r₁/2) r₂) (1/2)
  have rr : 0 < r := by positivity
  let h₀ := min (min (r₁/2/(R+1)) (ρ/2/(√(800/c)+1))) (1/2/(R+1))
  have hh₀ : 0 < h₀ := by positivity
  have k₁ : h₀*(R+1) ≤ r₁/2 := (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
  have k₂ : h₀*(√(800/c)+1) ≤ ρ/2 := (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have k₃ : h₀*(R+1) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have rr₁ : ball (0 : A.E) r ⊆ ball 0 r₁ := ball_subset_ball (by linarith [(min_le_left _ _).trans (min_le_left _ _) (a := r)])
  obtain ⟨G, sG, zG, nG, cG, eG, iG⟩ := shape r rr ((min_le_left _ _).trans (min_le_left _ _)) h₀ hh₀ k₁
  refine ⟨{ r := r, h₀ := h₀, R := R, G := G, r0 := rr, h0 := hh₀, R0 := R0, small := ?_, smooth := sG, zero := zG, nonneg := nG, centre := ?_, symm := ?_, eq := ?_ }⟩
  · have : r ≤ 1/2 := min_le_right _ _
    nlinarith
  · intro z hz v
    have hz' := r₁V (rr₁ hz)
    rw [cG z hz v, change_length s (V4 hz') (mφ hz') (law z hz')]; ring
  · intro h h0 hh z hz v hz'
    have e : z+h • v+h • -v = z := by module
    rw [eG h h0 hh z hz v (rr₁ hz'), eG h h0 hh _ hz' (-v) (by rw [e]; exact rr₁ hz), e, pairK_symm]; ring
  · intro h h0 hh z hz f hf
    have hz' := r₁V (rr₁ hz)
    rw [← iG h h0 hh z hz fun w => f (Scl s p w)]
    let k (y : A.E) : ℝ := pairK (amp s.net i) (Bm s (s.centre i)) h (φ z) y*(f (g • s.net.c i y)*(cur s).D i y)
    change ∫ y, k y = _
    have sup : ∫ y, k y = ∫ y in φ '' ball 0 r₁, k y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have : pairK (amp s.net i) (Bm s (s.centre i)) h (φ z) y = 0 := by
        by_contra ne
        refine hy (onto ?_)
        have n := heat_support s h0 c0 low (i := i) (z := φ z) (z' := y) ne
        have m := mem_ball_iff_norm.mp (hr₂ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz))
        rw [mem_ball_iff_norm]
        have t := norm_add_le (y-φ z) (φ z-x₀)
        rw [sub_add_sub_cancel] at t
        have : h*√(800/c) ≤ h₀*(√(800/c)+1) := by gcongr; linarith
        linarith
      simp only [k, this, zero_mul]
    rw [sup, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun w hw => ((sφ.contDiffAt (oV.mem_nhds (r₁V hw))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) inj]
    refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
    have hw' := r₁V hw
    have d : dens (s.metric p w) = |(fderiv ℝ φ w).det| * dens (s.metric (s.centre i) (φ w)) := dens_change (dT w hw') (law w hw')
    change |(fderiv ℝ φ w).det| • (pairK (amp s.net i) (Bm s (s.centre i)) h (φ z) (φ w)*
      (f (g • Scl s (s.centre i) (φ w))*dens (s.metric (s.centre i) (φ w)))) = _
    rw [← eφ w hw', smul_eq_mul, d]; ring

omit [MeasurableSpace A.E] [BorelSpace A.E] in
/-- Continuity in the charts of the net gives continuity in all small charts. -/
theorem Cts.scl {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Cts s.net f) (p : X) (g : Γ) :
    ContinuousOn (fun z => f (g • Scl s p z)) (ball 0 4) := by
  intro z hz
  obtain ⟨g', j, y, hy, e⟩ := s.net.cover (Scl s p z)
  obtain ⟨φ, V, oV, zV, -, φz, sφ, mφ, eφ, -⟩ := scl_change s (s.centre j) p g' (ball_subset_ball (by norm_num) hy) hz e.symm
  have c : ContinuousAt (fun w => f ((g*g') • s.net.c j (φ w))) z := by
    refine ContinuousAt.comp (g := fun w => f ((g*g') • s.net.c j w)) ?_ (sφ.continuousOn.continuousAt (oV.mem_nhds zV))
    exact (hf j (g*g')).continuousAt (isOpen_ball.mem_nhds (mφ zV))
  refine (c.congr ?_).continuousWithinAt
  filter_upwards [oV.mem_nhds zV] with w hw
  rw [eφ w hw, mul_smul]; rfl

variable {s}
theorem Germ.stay {p : X} {θ : A.E → ℝ} {T : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) {h : ℝ} (hh : h ∈ Ioo (-a.h₀) a.h₀) {z : A.E}
    (hz : z ∈ ball (0 : A.E) a.r) {v : A.E} (hv : ‖v‖ ≤ a.R) : z+h • v ∈ ball (0 : A.E) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have h₁ := (abs_lt.mpr hh).le
  calc ‖z+h • v‖ ≤ ‖z‖+|h| * ‖v‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ‖z‖+a.h₀*a.R := by gcongr; exact a.h0.le
    _ < 1 := by linarith [a.small]

theorem Germ.cont {p : X} {θ : A.E → ℝ} {T : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) {h : ℝ} (hh : h ∈ Ioo (-a.h₀) a.h₀) {z : A.E}
    (hz : z ∈ ball (0 : A.E) a.r) : Continuous fun v => a.G (h, z, v) :=
  continuousOn_univ.mp (a.smooth.continuousOn.comp (by fun_prop) fun v _ => ⟨hh, hz, mem_univ v⟩)

theorem Germ.int {p : X} {θ : A.E → ℝ} {T : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) {h : ℝ} (hh : h ∈ Ioo (-a.h₀) a.h₀) {z : A.E}
    (hz : z ∈ ball (0 : A.E) a.r) {u : A.E → ℝ} (hu : ContinuousOn u (ball 0 4)) : Integrable fun v => a.G (h, z, v)*u (z+h • v) := by
  have c : Continuous fun v : A.E => z+h • v := by fun_prop
  have off : ∀ v ∉ closedBall (0 : A.E) a.R, a.G (h, z, v) = 0 := fun v hv => a.zero h z v (by
    rw [mem_closedBall_zero_iff, not_le] at hv; exact hv.le)
  refine Continuous.integrable_of_hasCompactSupport (glue (S := closedBall 0 a.R) isClosed_closedBall (isOpen_ball.preimage c)
    (fun v hv => ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4) (a.stay hh hz (mem_closedBall_zero_iff.mp hv))) (a.cont hh hz) off
    (hu.comp c.continuousOn fun v hv => hv)) ?_
  exact HasCompactSupport.intro (isCompact_closedBall (0 : A.E) a.R) fun v hv => by rw [off v hv, zero_mul]

/-- The sum of two local forms. -/
def Germ.add {p : X} {θ θ' : A.E → ℝ} {T T' : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) (b : Germ s p θ' T') :
    Germ s p (fun z => θ z+θ' z) (fun h f x => T h f x+T' h f x) := by
  have r₁ : min a.r b.r ≤ a.r := min_le_left _ _
  have r₂ : min a.r b.r ≤ b.r := min_le_right _ _
  have R₁ : a.R ≤ max a.R b.R := le_max_left _ _
  have R₂ : b.R ≤ max a.R b.R := le_max_right _ _
  have h₁ : min a.h₀ b.h₀ ≤ a.h₀ := min_le_left _ _
  have h₂ : min a.h₀ b.h₀ ≤ b.h₀ := min_le_right _ _
  have a0 := a.h0
  have b0 := b.h0
  have m0 : 0 < min a.h₀ b.h₀ := lt_min a0 b0
  have M0 : 0 < max a.R b.R := lt_max_of_lt_left a.R0
  have s₁ : Ioo (-min a.h₀ b.h₀) (min a.h₀ b.h₀) ⊆ Ioo (-a.h₀) a.h₀ := Ioo_subset_Ioo (neg_le_neg h₁) h₁
  have s₂ : Ioo (-min a.h₀ b.h₀) (min a.h₀ b.h₀) ⊆ Ioo (-b.h₀) b.h₀ := Ioo_subset_Ioo (neg_le_neg h₂) h₂
  have b₁ : ball (0 : A.E) (min a.r b.r) ⊆ ball 0 a.r := ball_subset_ball r₁
  have b₂ : ball (0 : A.E) (min a.r b.r) ⊆ ball 0 b.r := ball_subset_ball r₂
  exact
  { r := min a.r b.r, h₀ := min a.h₀ b.h₀, R := max a.R b.R, G := fun x => a.G x+b.G x
    r0 := lt_min a.r0 b.r0, h0 := m0, R0 := M0
    small := by
      rcases max_cases a.R b.R with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · have := mul_le_mul_of_nonneg_right h₁ a.R0.le
        linarith [a.small]
      · have := mul_le_mul_of_nonneg_right h₂ b.R0.le
        linarith [b.small]
    smooth := (a.smooth.mono (prod_mono s₁ (prod_mono b₁ subset_rfl))).add (b.smooth.mono (prod_mono s₂ (prod_mono b₂ subset_rfl)))
    zero := fun h z v hv => by rw [a.zero h z v (R₁.trans hv), b.zero h z v (R₂.trans hv), add_zero]
    nonneg := fun h hh z hz v => add_nonneg (a.nonneg h (s₁ hh) z (b₁ hz) v) (b.nonneg h (s₂ hh) z (b₂ hz) v)
    centre := fun z hz v => by rw [a.centre z (b₁ hz) v, b.centre z (b₂ hz) v]; ring
    symm := fun h h0 hh z hz v hz' => by
      rw [mul_add, mul_add, a.symm h h0 (hh.trans_le h₁) z (b₁ hz) v (b₁ hz'), b.symm h h0 (hh.trans_le h₂) z (b₂ hz) v (b₂ hz')]
    eq := fun h h0 hh z hz f hf => by
      have cu : ContinuousOn (fun w => f (Scl s p w)) (ball 0 4) := by simpa only [one_smul] using hf.scl s p 1
      have m := lt_min_iff.mp hh
      rw [a.eq h h0 (hh.trans_le h₁) z (b₁ hz) f hf, b.eq h h0 (hh.trans_le h₂) z (b₂ hz) f hf, ← mul_add, ← integral_add]
      · simp only [add_mul]
      · exact a.int ⟨by linarith, m.1⟩ (b₁ hz) cu
      · exact b.int ⟨by linarith, m.2⟩ (b₂ hz) cu }

/-- The empty sum. -/
def Germ.nil (p : X) : Germ s p (fun _ => 0) (fun _ _ _ => 0) where
  r := 1/2
  h₀ := 1/2
  R := 1
  G _ := 0
  r0 := by norm_num
  h0 := by norm_num
  R0 := one_pos
  small := by norm_num
  smooth := contDiffOn_const
  zero _ _ _ _ := rfl
  nonneg _ _ _ _ _ := le_rfl
  centre _ _ _ := by rw [zero_mul]
  symm _ _ _ _ _ _ _ := by rw [mul_zero, mul_zero]
  eq _ _ _ _ _ _ _ := by simp

theorem Germ.sum {κ : Type*} (S : Finset κ) {p : X} {θ : κ → A.E → ℝ} {T : κ → ℝ → (X → ℝ) → A.E → ℝ} (a : ∀ k, Nonempty (Germ s p (θ k) (T k))) :
    Nonempty (Germ s p (fun z => ∑ k ∈ S, θ k z) fun h f x => ∑ k ∈ S, T k h f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨Germ.nil p⟩
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    obtain ⟨b⟩ := ih
    obtain ⟨a⟩ := a k
    exact ⟨a.add b⟩

/-- A smaller neighbourhood. -/
def Germ.near {p : X} {θ θ' : A.E → ℝ} {T T' : ℝ → (X → ℝ) → A.E → ℝ} (a : Germ s p θ T) {ρ : ℝ} (ρ0 : 0 < ρ) (h₁ : ∀ z ∈ ball (0 : A.E) ρ, θ z = θ' z)
    (h₂ : ∀ h f, ∀ z ∈ ball (0 : A.E) ρ, T h f z = T' h f z) : Germ s p θ' T' :=
  have b : ball (0 : A.E) (min a.r ρ) ⊆ ball 0 a.r := ball_subset_ball (min_le_left _ _)
  have b' : ball (0 : A.E) (min a.r ρ) ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  { r := min a.r ρ, h₀ := a.h₀, R := a.R, G := a.G, r0 := lt_min a.r0 ρ0, h0 := a.h0, R0 := a.R0
    small := by linarith [a.small, min_le_left a.r ρ]
    smooth := a.smooth.mono (prod_mono subset_rfl (prod_mono b subset_rfl))
    zero := a.zero
    nonneg := fun h hh z hz => a.nonneg h hh z (b hz)
    centre := fun z hz v => by rw [a.centre z (b hz), h₁ z (b' hz)]
    symm := fun h h0 hh z hz v hz' => a.symm h h0 hh z (b hz) v (b hz')
    eq := fun h h0 hh z hz f hf => by rw [← h₂ h f z (b' hz), a.eq h h0 hh z (b hz) f hf] }

theorem part_germ (p : X) (i : s.net.ι) (g : Γ) :
    Nonempty (Germ s p (fun z => s.net.ext i (fun x => amp s.net i x^2) (g⁻¹ • Scl s p z)) (fun h f z => part₁ s i g h f (Scl s p z))) := by
  have h04 : (0 : A.E) ∈ ball (0 : A.E) 4 := mem_ball_self (by norm_num)
  by_cases ex : ∃ x ∈ closedBall (0 : A.E) 3, Scl s p 0 = g • Scl s (s.centre i) x
  swap
  · -- the translate of the chart is away from the point
    push Not at ex
    let _ := A.top
    have := A.t2
    have cl := ((s.compact (s.centre i) (R := 3) (by norm_num)).isClosed.preimage (A.smul_cont g⁻¹))
    have c : ContinuousAt (Scl s p) 0 := ((A.cont p).comp (continuous_const_smul _).continuousOn fun x hx =>
      s.mem (R := 4) (by norm_num) hx).continuousAt (isOpen_ball.mem_nhds h04)
    have n := c.eventually (cl.isOpen_compl.mem_nhds (by
      rintro ⟨x, hx, e⟩
      refine ex x hx ?_
      change Scl s (s.centre i) x = g⁻¹ • Scl s p 0 at e
      rw [e, smul_inv_smul]))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp n
    have far (u : A.E → ℝ) (off : ∀ x ∉ closedBall (0 : A.E) 3, u x = 0) (z : A.E) (hz : z ∈ ball (0 : A.E) (min r (1/2))) :
        s.net.ext i u (g⁻¹ • Scl s p z) = 0 := by
      by_cases e : ∃ x ∈ ball (0 : A.E) 4, s.net.c i x = g⁻¹ • Scl s p z
      · obtain ⟨x, hx, e⟩ := e
        rw [← e, ext_at i u hx]
        refine (s.net.chart i).total_zero off fun h3 => hr z (ball_subset_ball (min_le_left _ _) hz) ⟨x, h3, e⟩
      · push Not at e
        exact ext_none i u e
    exact ⟨{ r := min r (1/2), h₀ := 1/2, R := 1, G := fun _ => 0, r0 := by positivity, h0 := by norm_num, R0 := one_pos
             small := by linarith [min_le_right r (1/2)]
             smooth := contDiffOn_const, zero := fun _ _ _ _ => rfl, nonneg := fun _ _ _ _ _ => le_rfl
             centre := fun z hz v => by
              rw [far _ (fun x hx => by rw [amp_off _ i hx, zero_pow two_ne_zero]) z hz, zero_mul]
             symm := fun _ _ _ _ _ _ _ => by rw [mul_zero, mul_zero]
             eq := fun h _ _ z hz f _ => by
              rw [part₁, far _ (fun x hx => (heat s h).seg_off _ i _ hx) z hz]; simp }⟩
  obtain ⟨x₀, hx₀, e₀⟩ := ex
  obtain ⟨φ, V, oV, V0, V4, -, sφ, mφ, eφ, -⟩ := scl_change s (s.centre i) p g (three_sub hx₀) h04 e₀
  let R := s.net.chart i
  have H (a : R.G) := germ_single s p i g (φ:=R.turn a ∘ φ) oV V0 V4
    ((R.turn a).contDiff.comp_contDiffOn sφ) (fun z hz => (R.mem a).mpr (mφ hz))
    (fun z hz => by
      change Scl s p z = g • s.net.c i (R.turn a (φ z))
      rw [R.fixed a _ (mφ hz)]
      exact eφ z hz)
  obtain ⟨b⟩ := Germ.sum Finset.univ H
  obtain ⟨δ,d,m⟩ := Metric.isOpen_iff.mp oV _ V0
  refine ⟨b.near d (fun z hz => ?_) (fun h f z hz => ?_)⟩
  · rw [eφ z (m hz), inv_smul_smul]
    symm
    exact ext_at i _ (mφ (m hz))
  · rw [part₁,eφ z (m hz), inv_smul_smul]
    symm
    exact ext_at i _ (mφ (m hz))

/-- The local form of the kernel at a point. -/
theorem exists_germ (p : X) : Nonempty (Germ s p (fun _ => 1) fun h f z => (heat s h).op (cur s) f (Scl s p z)) := by
  classical
  have h04 : (0 : A.E) ∈ ball (0 : A.E) 4 := mem_ball_self (by norm_num)
  obtain ⟨g₀, j, y, hy, e⟩ := s.net.cover (Scl s p 0)
  obtain ⟨φ, V, oV, V0, -, φ0, sφ, mφ, eφ, -⟩ := scl_change s (s.centre j) p g₀ (ball_subset_ball (by norm_num) hy) h04 e.symm
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.mp oV 0 V0
  let S (i : s.net.ι) : Finset Γ := (s.net.finite i j).toFinset.image fun g => g₀*g
  have hS (z : A.E) (hz : z ∈ ball (0 : A.E) ρ) (i : s.net.ι) : Hit s.net i (Scl s p z) ⊆ S i := by
    rintro g ⟨x, hx, ex⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g₀⁻¹*g, ?_, mul_inv_cancel_left _ _⟩)
    rw [Set.Finite.mem_toFinset]
    refine ⟨x, hx, φ z, mφ (hρ hz), ?_⟩
    rw [mul_smul, ← ex, eφ z (hρ hz), inv_smul_smul]; rfl
  obtain ⟨a⟩ := Germ.sum Finset.univ fun i : s.net.ι => Germ.sum (S i) fun g => part_germ (s:=s) p i g
  refine ⟨a.near ρ0 (fun z hz => ?_) fun h f z hz => ((heat s h).op_sum (cur s) f (hS z hz)).symm⟩
  rw [← amp_sum s.net (Scl s p z)]
  refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ fun g hg => ?_).symm
  by_contra no
  exact hg (ext_hit (fun h => no (hS z hz i h)) _)
end HarmonicMaps
