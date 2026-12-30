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

public import LeanK6.SphereIntegrality.HarmonicMaps.Cover
public import LeanK6.SphereIntegrality.HarmonicMaps.Overlap
public import LeanK6.SphereIntegrality.HarmonicMaps.Maps

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The barycentres of a map for the kernel -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open HMap (retr retr_in retr_norm retr_lip)
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale}

/-- Continuity in the charts of the net. -/
theorem cts_iff {Y : Type*} [TopologicalSpace Y] {f : X → Y} : Cts s.net f ↔ @Continuous X Y A.top _ f := by
  let _ := A.top
  constructor
  · refine fun h => continuous_iff_continuousAt.mpr fun p => ?_
    have h0 : (0 : A.E) ∈ ball 0 (A.r p) := mem_ball_self (A.pos p)
    have c := (Cts.scl s h p 1).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 4)))
    have e := A.nhds_chart p h0
    rw [A.centre] at e
    rw [ContinuousAt, ← e, tendsto_map'_iff]
    have t : Tendsto (fun z : A.E => (s.δ p)⁻¹ • z) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : A.E => (s.δ p)⁻¹ • z := by fun_prop
      simpa using this.tendsto 0
    have := c.tendsto.comp t
    simp only [one_smul, scl_zero] at this
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, Scl, smul_smul, mul_inv_cancel₀ (s.pos p).ne', one_smul]
  · intro h i g
    refine (h.comp (A.smul_cont g)).comp_continuousOn ?_
    refine (A.cont _).comp (by fun_prop : Continuous fun z : A.E => s.δ i.1 • z).continuousOn fun z hz => ?_
    exact s.mem (by norm_num) hz

section Pairs
variable {Y : Type} [MetricSpace Y] [Hadamard Y]

theorem dist_conv : ConvFun fun z : WithLp 2 (Y × Y) => dist z.fst z.snd := fun x y => mid_dist_mid x.fst x.snd y.fst y.snd

theorem dist_cont : Continuous fun z : WithLp 2 (Y × Y) => dist z.fst z.snd :=
  (WithLp.continuous_fst 2 _ _).dist (WithLp.continuous_snd 2 _ _)

/-- The barycentres of two mixtures. -/
theorem mix_pair [ProperSpace Y] {L L' : Avg Y} {T : Avg (WithLp 2 (Y × Y))} (h₁ : ∀ f : Y → ℝ, Continuous f → T.L (fun x => f x.fst) = L.L f)
    (h₂ : ∀ f : Y → ℝ, Continuous f → T.L (fun x => f x.snd) = L'.L f) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) {v v' m m' : Y}
    (hm : (L.mix ε ε0 ε1 v).IsBar m) (hm' : (L'.mix ε ε0 ε1 v').IsBar m') {F : WithLp 2 (Y × Y) → ℝ} (cF : Continuous F) (hF : ConvFun F) :
    F (WithLp.toLp 2 (m, m')) ≤ (1-ε)*T.L F+ε*F (WithLp.toLp 2 (v, v')) :=
  (hm.pair (T.mix ε ε0 ε1 (WithLp.toLp 2 (v, v'))) (fun f cf => by
    change (1-ε)*T.L (fun x => f x.fst)+ε*f v = (1-ε)*L.L f+ε*f v
    rw [h₁ f cf]) (fun f cf => by
    change (1-ε)*T.L (fun x => f x.snd)+ε*f v' = (1-ε)*L'.L f+ε*f v'
    rw [h₂ f cf]) hm').jensen cF hF
end Pairs

variable [MeasurableSpace A.E] [BorelSpace A.E] {Y : Type} [MetricSpace Y] [Hadamard Y]

theorem cts_pair {U V : X → Y} (hU : Cts s.net U) (hV : Cts s.net V) : Cts s.net fun x => WithLp.toLp 2 (U x, V x) := fun i g =>
  (WithLp.prod_continuous_toLp 2 Y Y).comp_continuousOn ((hU i g).prodMk (hV i g))

/-- `V` is the map of the barycentres for `U`. -/
def Next (h ε : ℝ) (u₀ U V : X → Y) : Prop := ∃ (pos : ∀ x, 0 < mass s h x) (hU : Cts s.net U) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1),
  ∀ x, ((avg (pos x) hU).mix ε ε0 ε1 (u₀ x)).IsBar (V x)

theorem exists_next [ProperSpace Y] {h ε : ℝ} (u₀ : X → Y) {U : X → Y} (pos : ∀ x, 0 < mass s h x) (hU : Cts s.net U) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    ∃ V, Next (s := s) h ε u₀ U V := by
  choose V hV using fun x => ((avg (pos x) hU).mix ε ε0 ε1 (u₀ x)).exists_bar
  exact ⟨V, pos, hU, ε0, ε1, hV⟩

namespace Next
variable {h ε : ℝ} {u₀ U V U' V' : X → Y}

/-- The step is a contraction. -/
theorem contract [ProperSpace Y] (n : Next (s := s) h ε u₀ U V) (n' : Next (s := s) h ε u₀ U' V') {S : ℝ} (hS : ∀ x, dist (U x) (U' x) ≤ S) (x : X) :
    dist (V x) (V' x) ≤ (1-ε)*S := by
  obtain ⟨pos, hU, ε0, ε1, hV⟩ := n
  obtain ⟨_, hU', _, _, hV'⟩ := n'
  have := mix_pair (T := avg (pos x) (cts_pair hU hU')) (L := avg (pos x) hU) (L' := avg (pos x) hU') (fun _ _ => rfl) (fun _ _ => rfl)
    ε0 ε1 (hV x) (hV' x) dist_cont dist_conv
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, mul_zero, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_left (Avg.le_of _ dist_cont ?_) (by linarith))
  rintro _ ⟨y, -, rfl⟩
  exact hS y

theorem equi [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] (n : Next (s := s) h ε u₀ U V) (e₀ : ∀ (g : Γ) x, u₀ (g • x) = g • u₀ x)
    (e : ∀ (g : Γ) x, U (g • x) = g • U x) (g : Γ) (x : X) : V (g • x) = g • V x := by
  obtain ⟨pos, hU, ε0, ε1, hV⟩ := n
  refine Avg.IsBar.unique (hV (g • x)) fun a => ?_
  have key (a : Y) : ((avg (pos (g • x)) hU).mix ε ε0 ε1 (u₀ (g • x))).L (fun y => dist a y^2) =
      ((avg (pos x) hU).mix ε ε0 ε1 (u₀ x)).L fun y => dist (g⁻¹ • a) y^2 := by
    have d (b : Y) : dist a (g • b) = dist (g⁻¹ • a) b := by rw [← dist_smul g⁻¹ a (g • b), inv_smul_smul]
    simp only [Avg.mix, avg, mass_inv, Ker.op_move, e, e₀, d]
  rw [key, key, inv_smul_smul]
  exact hV x _

theorem mem [ProperSpace Y] (n : Next (s := s) h ε u₀ U V) {C : Set Y} (cl : IsClosed C) (hC : Conv C) (h₀ : ∀ x, u₀ x ∈ C) (hU : ∀ x, U x ∈ C) (x : X) :
    V x ∈ C := by
  obtain ⟨pos, _, ε0, ε1, hV⟩ := n
  refine (hV x).mem cl hC ?_
  rintro _ (rfl | ⟨y, -, rfl⟩)
  exacts [h₀ x, hU y]
end Next

namespace Walk
variable {p : X} (w : Walk s p) {h ε : ℝ}

/-- The density of the step. -/
def q (h : ℝ) (y ζ : A.E) : ℝ := w.g (h, y, ζ)/w.tot h y

/-- The map in the chart, after a step. -/
def see (U : X → Y) (h : ℝ) (y ζ : A.E) : Y := U (A.c p (retr w.r (y+h • w.τ y ζ)))

variable {w} in
theorem two (h0 : 0 < h) (hh : h ≤ w.h₀/2) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) {ζ : A.E} (hζ : ‖ζ‖ ≤ w.R) :
    ‖y+h • w.τ y ζ‖ ≤ w.r := by
  have r0 := w.r0
  have R0 := w.hR
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  have n := (near_one (w.near y hy')).1
  rw [mem_closedBall_zero_iff] at hy
  calc ‖y+h • w.τ y ζ‖ ≤ ‖y‖+h*(2*w.R) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        gcongr
        exact ((w.τ y).le_opNorm ζ).trans (by gcongr)
    _ ≤ w.r/2+w.h₀/2*(2*w.R) := by gcongr
    _ ≤ w.r := by linarith [w.small]

theorem in_ball {x : A.E} (hx : ‖x‖ ≤ w.r) : x ∈ ball (0 : A.E) (A.r p) := by
  rw [mem_ball_zero_iff]; linarith [w.room, w.r0]

theorem see_eq {U : X → Y} (h0 : 0 < h) (hh : h ≤ w.h₀/2) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) {ζ : A.E} (hζ : ‖ζ‖ ≤ w.R) :
    w.see U h y ζ = U (A.c p (y+h • w.τ y ζ)) := by
  rw [see, retr_in w.r0 (two h0 hh hy hζ)]

omit [Hadamard Y] in
theorem see_cont {U : X → Y} (hU : Cts s.net U) : ContinuousOn (fun x : A.E × A.E => w.see U h x.1 x.2) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) := by
  let _ := A.top
  have r0 := w.r0
  have cr : Continuous (retr (E := A.E) w.r) := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact retr_lip r0 x y).continuous
  have ct : ContinuousOn (fun x : A.E × A.E => w.τ x.1 x.2) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) :=
    (ContinuousOn.comp (g := w.τ) (f := Prod.fst) (t := ball (0 : A.E) w.r) w.sτ.continuousOn continuousOn_fst
      fun x hx => closedBall_subset_ball (by linarith) (mem_prod.mp hx).1).clm_apply continuousOn_snd
  have c : ContinuousOn (fun x : A.E × A.E => retr w.r (x.1+h • w.τ x.1 x.2)) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) :=
    cr.comp_continuousOn (continuousOn_fst.add (ct.const_smul h))
  have cU : ContinuousOn (fun z : A.E => U (A.c p z)) (ball (0 : A.E) (A.r p)) := (cts_iff.mp hU).comp_continuousOn (A.cont p)
  exact cU.comp c fun x _ => w.in_ball (retr_norm r0 _)

omit [Hadamard Y] in
theorem see_slice {U : X → Y} (hU : Cts s.net U) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) : Continuous (w.see U h y) := by
  have c : Continuous fun ζ : A.E => (y, ζ) := by fun_prop
  have := (w.see_cont (h := h) hU).comp_continuous c fun ζ => ⟨hy, mem_univ ζ⟩
  exact this

variable {w}

theorem tot_of_mass (pos : ∀ x, 0 < mass s h x) (h0 : 0 < h) (hh : h ≤ w.h₀/2) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) : 0 < w.tot h y := by
  have r0 := w.r0
  have := pos (A.c p y)
  rw [w.mass_eq h0 (by linarith [w.h0]) (closedBall_subset_ball (by linarith) hy)] at this
  exact pos_of_mul_pos_right this (by positivity)

theorem q_dens (pos : ∀ x, 0 < mass s h x) (h0 : 0 < h) (hh : h ≤ w.h₀/2) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) : Dens w.R (w.q h y) := by
  have r0 := w.r0
  have h₀0 := w.h0
  have t := tot_of_mass pos h0 hh hy
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, by linarith⟩
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  refine ⟨?_, fun ζ => div_nonneg (w.nonneg h hh' y hy' ζ) t.le, fun ζ hζ => ?_, ?_⟩
  · exact (continuousOn_univ.mp (w.smooth.continuousOn.comp (by fun_prop : Continuous fun ζ : A.E => (h, y, ζ)).continuousOn fun ζ _ => ⟨hh', hy', mem_univ ζ⟩)).div_const _
  · rw [q, w.zero h hh' y hy' ζ hζ.le, zero_div]
  · simp only [q]
    rw [integral_div]
    exact div_self t.ne'

/-- The average in the chart. -/
theorem law {U : X → Y} (hU : Cts s.net U) (pos : ∀ x, 0 < mass s h x) (h0 : 0 < h) (hh : h ≤ w.h₀/2) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2))
    {f : Y → ℝ} (cf : Continuous f) : (avg (pos (A.c p y)) hU).L f = ∫ ζ, w.q h y ζ*f (w.see U h y ζ) := by
  have r0 := w.r0
  have h₀0 := w.h0
  have t := tot_of_mass pos h0 hh hy
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, by linarith⟩
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  change (mass s h (A.c p y))⁻¹*_ = _
  rw [w.mass_eq h0 hh'.2 hy', w.eq h h0 hh'.2 y hy' _ (hU.comp _ cf), mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (by positivity), one_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  by_cases hζ : ‖ζ‖ ≤ w.R
  · rw [w.see_eq h0 hh hy hζ, q]; ring
  · rw [q, w.zero h hh' y hy' ζ (not_le.mp hζ).le]; simp
/-- The barycentres at two points, by a coupling of the steps. -/
theorem step [ProperSpace Y] {u₀ U V : X → Y} (n : Next (s := s) h ε u₀ U V) (h0 : 0 < h) (hh : h ≤ w.h₀/2)
    {y y' : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) (hy' : y' ∈ closedBall (0 : A.E) (w.r/2))
    {F : WithLp 2 (Y × Y) → ℝ} (cF : Continuous F) (hF : ConvFun F) (π : Measure (A.E × A.E)) [IsProbabilityMeasure π]
    (m₁ : π.map Prod.fst = dense (w.q h y)) (m₂ : π.map Prod.snd = dense (w.q h y')) :
    F (WithLp.toLp 2 (V (A.c p y), V (A.c p y'))) ≤
      (1-ε)*∫ ζ, F (WithLp.toLp 2 (w.see U h y ζ.1, w.see U h y' ζ.2)) ∂π+ε*F (WithLp.toLp 2 (u₀ (A.c p y), u₀ (A.c p y'))) := by
  obtain ⟨pos, hU, ε0, ε1, hV⟩ := n
  have d₁ := q_dens (w := w) pos h0 hh hy
  have d₂ := q_dens (w := w) pos h0 hh hy'
  have c₁ := w.see_slice (h := h) hU hy
  have c₂ := w.see_slice (h := h) hU hy'
  have c : Continuous fun ζ : A.E × A.E => WithLp.toLp 2 (w.see U h y ζ.1, w.see U h y' ζ.2) :=
    (WithLp.prod_continuous_toLp 2 Y Y).comp ((c₁.comp continuous_fst).prodMk (c₂.comp continuous_snd))
  have s₁ := d₁.supp
  have s₂ := d₂.supp
  rw [← m₁] at s₁
  rw [← m₂] at s₂
  have sup := (ae_of_ae_map measurable_fst.aemeasurable s₁).and (ae_of_ae_map measurable_snd.aemeasurable s₂)
  let T : Avg (WithLp 2 (Y × Y)) := Avg.ofMeasure π _ c.aestronglyMeasurable
    ((fun ζ : A.E × A.E => WithLp.toLp 2 (w.see U h y ζ.1, w.see U h y' ζ.2)) '' (closedBall 0 w.R ×ˢ closedBall 0 w.R))
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image c)
    (sup.mono fun ζ hζ => ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hζ.1, mem_closedBall_zero_iff.mpr hζ.2⟩, rfl⟩)
  refine mix_pair (T := T) (L := avg (pos _) hU) (L' := avg (pos _) hU) (fun f cf => ?_) (fun f cf => ?_) ε0 ε1 (hV _) (hV _) cF hF
  · rw [law hU pos h0 hh hy cf, ← dense_int d₁.meas.measurable d₁.nonneg, ← m₁,
      integral_map (f := fun ζ => f (w.see U h y ζ)) measurable_fst.aemeasurable (cf.comp c₁).aestronglyMeasurable]
    rfl
  · rw [law hU pos h0 hh hy' cf, ← dense_int d₂.meas.measurable d₂.nonneg, ← m₂,
      integral_map (f := fun ζ => f (w.see U h y' ζ)) measurable_snd.aemeasurable (cf.comp c₂).aestronglyMeasurable]
    rfl

theorem q_cont (pos : ∀ x, 0 < mass s h x) (h0 : 0 < h) (hh : h ≤ w.h₀/2) :
    ContinuousOn (fun x : A.E × A.E => w.q h x.1 x.2) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) := by
  have r0 := w.r0
  have h₀0 := w.h0
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, by linarith⟩
  have cg : ContinuousOn (fun x : A.E × A.E => w.g (h, x.1, x.2)) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) :=
    ContinuousOn.comp (g := w.g) (f := fun x : A.E × A.E => (h, x.1, x.2)) w.smooth.continuousOn
      (by fun_prop : Continuous fun x : A.E × A.E => (h, x.1, x.2)).continuousOn
      fun x hx => ⟨hh', closedBall_subset_ball (by linarith) (mem_prod.mp hx).1, mem_univ _⟩
  have ct : ContinuousOn (w.tot h) (closedBall (0 : A.E) (w.r/2)) :=
    continuousOn_integral_of_compact_support (f := fun y ζ => w.g (h, y, ζ)) (isCompact_closedBall (0 : A.E) w.R) cg fun y ζ hy hζ =>
      w.zero h hh' y (closedBall_subset_ball (by linarith) hy) ζ (by rw [mem_closedBall_zero_iff, not_le] at hζ; exact hζ.le)
  exact cg.div (ct.comp continuousOn_fst fun x hx => (mem_prod.mp hx).1) fun x hx => (tot_of_mass pos h0 hh (mem_prod.mp hx).1).ne'

/-- The map of the barycentres is continuous. -/
theorem next_at [ProperSpace Y] {u₀ U V : X → Y} (n : Next (s := s) h ε u₀ U V) (hu : Cts s.net u₀) (h0 : 0 < h) (hh : h ≤ w.h₀/2)
    {y₀ : A.E} (hy₀ : y₀ ∈ ball (0 : A.E) (w.r/2)) : ContinuousAt (fun y => V (A.c p y)) y₀ := by
  have r0 := w.r0
  have pos := n.1
  have hU := n.2.1
  have ε0 := n.2.2.1
  have ε1 := n.2.2.2.1
  have B0 : y₀ ∈ closedBall (0 : A.E) (w.r/2) := ball_subset_closedBall hy₀
  have d₀ := q_dens (w := w) pos h0 hh B0
  -- a bound of the distances
  have sc := w.see_cont (h := h) hU
  have K : IsCompact (closedBall (0 : A.E) (w.r/2) ×ˢ closedBall (0 : A.E) w.R) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp (K.image_of_continuousOn (sc.mono (prod_mono_right (subset_univ _)))).isBounded
  let P := LinearIsometryEquiv.refl ℝ A.E
  let l (y ζ : A.E) : ℝ := lapQ (w.q h y₀) (w.q h y) P ζ
  let Φ (y : A.E) : ℝ := (∫ ζ, l y ζ*dist (w.see U h y₀ ζ) (w.see U h y ζ))+M*(1-∫ ζ, l y ζ)
  have cq := q_cont (w := w) pos h0 hh
  have cl : ContinuousOn (fun x : A.E × A.E => l x.1 x.2) (closedBall (0 : A.E) (w.r/2) ×ˢ univ) :=
    continuous_min.comp_continuousOn (ContinuousOn.prodMk (f := fun x : A.E × A.E => w.q h y₀ x.2) (d₀.meas.comp continuous_snd).continuousOn cq)
  have off (y : A.E) (hy : y ∈ closedBall (0 : A.E) (w.r/2)) (ζ : A.E) (hζ : ζ ∉ closedBall (0 : A.E) w.R) : l y ζ = 0 :=
    lapQ_off d₀ (q_dens (w := w) pos h0 hh hy) P ζ (by simpa using hζ)
  have c₁ : ContinuousOn (fun y => ∫ ζ, l y ζ) (closedBall (0 : A.E) (w.r/2)) :=
    continuousOn_integral_of_compact_support (isCompact_closedBall (0 : A.E) w.R) cl fun y ζ hy hζ => off y hy ζ hζ
  have c₂ : ContinuousOn (fun y => ∫ ζ, l y ζ*dist (w.see U h y₀ ζ) (w.see U h y ζ)) (closedBall (0 : A.E) (w.r/2)) := by
    refine continuousOn_integral_of_compact_support (isCompact_closedBall (0 : A.E) w.R) ?_ fun y ζ hy hζ => by rw [off y hy ζ hζ, zero_mul]
    exact cl.mul (continuous_dist.comp_continuousOn (ContinuousOn.prodMk (f := fun x : A.E × A.E => w.see U h y₀ x.2) ((w.see_slice hU B0).comp continuous_snd).continuousOn sc))
  have cΦ : ContinuousOn Φ (closedBall (0 : A.E) (w.r/2)) := c₂.add (continuousOn_const.mul (continuousOn_const.sub c₁))
  have Φ0 : Φ y₀ = 0 := by
    have : l y₀ = w.q h y₀ := funext fun ζ => min_self _
    simp only [Φ, this, dist_self, mul_zero, integral_zero, d₀.one, sub_self, add_zero]
  have N : closedBall (0 : A.E) (w.r/2) ∈ 𝓝 y₀ := mem_of_superset (isOpen_ball.mem_nhds hy₀) ball_subset_closedBall
  have tΦ : Tendsto Φ (𝓝 y₀) (𝓝 0) := by
    have := cΦ.continuousAt N
    rwa [ContinuousAt, Φ0] at this
  have cu : ContinuousAt (fun y => u₀ (A.c p y)) y₀ := by
    let _ := A.top
    exact ((cts_iff.mp hu).comp_continuousOn (A.cont p)).continuousAt (isOpen_ball.mem_nhds (w.in_ball (by rw [mem_ball_zero_iff] at hy₀; linarith)))
  have tu : Tendsto (fun y => dist (u₀ (A.c p y₀)) (u₀ (A.c p y))) (𝓝 y₀) (𝓝 0) := by
    have := (tendsto_const_nhds (x := u₀ (A.c p y₀))).dist cu
    rwa [dist_self] at this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun y => (1-ε)*Φ y+ε*dist (u₀ (A.c p y₀)) (u₀ (A.c p y))) (𝓝 y₀) (𝓝 0) := by
    simpa using (tΦ.const_mul (1-ε)).add (tu.const_mul ε)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [N] with y hy
  obtain ⟨π, pπ, m₁, m₂, -, H⟩ := exists_overlap d₀ (q_dens (w := w) pos h0 hh hy) P
  have h₁ := step (w := w) n h0 hh B0 hy dist_cont dist_conv π m₁ m₂
  have h₂ := H (fun x => dist (w.see U h y₀ x.1) (w.see U h y x.2)) M
    (((w.see_slice hU B0).comp continuous_fst).dist ((w.see_slice hU hy).comp continuous_snd)) fun x h₁ h₂ => by
      rw [abs_of_nonneg dist_nonneg]
      exact hM ⟨(y₀, x.1), ⟨B0, mem_closedBall_zero_iff.mpr h₁⟩, rfl⟩ ⟨(y, x.2), ⟨hy, mem_closedBall_zero_iff.mpr h₂⟩, rfl⟩
  have h₃ := (abs_le.mp h₂).2
  rw [dist_comm]
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  simp only [Φ, l]
  exact sub_le_iff_le_add'.mp h₃
end Walk

variable (s) in
/-- For small widths, all maps of the barycentres are continuous. -/
theorem next_cts : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] (ε : ℝ) (u₀ U V : X → Y), Next (s := s) h ε u₀ U V → Cts s.net u₀ → (∀ (g : Γ) x, V (g • x) = g • V x) → Cts s.net V := by
  let _ := A.top
  suffices H : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (x : X), ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y]
      [IsIsometricSMul Γ Y] (ε : ℝ) (u₀ U V : X → Y), Next (s := s) h ε u₀ U V → Cts s.net u₀ → (∀ (g : Γ) x, V (g • x) = g • V x) →
        ContinuousAt V x by
    obtain ⟨h₁, h₁0, H⟩ := H
    exact ⟨h₁, h₁0, fun h h0 hh Y _ _ _ _ _ ε u₀ U V n hu e =>
      cts_iff.mpr (continuous_iff_continuousAt.mpr fun x => H h h0 hh x Y ε u₀ U V n hu e)⟩
  refine uniform (A := A) (P := fun h x => ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] (ε : ℝ) (u₀ U V : X → Y), Next (s := s) h ε u₀ U V → Cts s.net u₀ → (∀ (g : Γ) x, V (g • x) = g • V x) →
      ContinuousAt V x) (fun h g x hx Y _ _ _ _ _ ε u₀ U V n hu e => ?_) fun p => ?_
  · have c := hx Y ε u₀ U V n hu e
    have c' : ContinuousAt (fun y => g • V (g⁻¹ • y)) (g • x) := by
      refine ((isometry_smul Y g).continuous.continuousAt).comp (ContinuousAt.comp (g := V) ?_ (A.smul_cont g⁻¹).continuousAt)
      rwa [inv_smul_smul]
    refine c'.congr (.of_forall fun y => ?_)
    beta_reduce
    rw [e, smul_inv_smul]
  · obtain ⟨w⟩ := exists_walk s p
    have r0 := w.r0
    have h₀0 := w.h0
    refine ⟨w.r/2, by positivity, w.h₀/2, by positivity, fun h h0 hh y hy Y _ _ _ _ _ ε u₀ U V n hu e => ?_⟩
    have c := w.next_at n hu h0 hh.le hy
    have e := A.nhds_chart p (w.in_ball (x := y) (by rw [mem_ball_zero_iff] at hy; linarith))
    rw [ContinuousAt, ← e, tendsto_map'_iff]
    exact c
end HarmonicMaps
