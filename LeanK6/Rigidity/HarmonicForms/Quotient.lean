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

public import LeanK6.Rigidity.HarmonicForms.Tension
public import LeanK6.Rigidity.HarmonicForms.Doubling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

/-! §4.1. The largest quotient of the values of a metric at two points. For
a metric whose tension is bounded by the metric, its logarithm is bounded
by a multiple of the distance. It gives the gradient estimate for harmonic
metrics. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

namespace Form
/-- The Cauchy–Schwarz inequality for a metric. -/
theorem cauchy {B : Form J} (hB : B ∈ Pos J) (v w : E) :
    ⟪op B v,w⟫^2 ≤ ⟪op B v,v⟫*⟪op B w,w⟫ := by
  rcases eq_or_ne w 0 with rfl | w0
  · simp
  have p := hB w w0
  have n := Pos.nonneg hB (v-(⟪op B v,w⟫/⟪op B w,w⟫) • w)
  rw [map_sub,map_smul] at n
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at n
  rw [sa' B w v] at n
  have e : ⟪op B v,w⟫/⟪op B w,w⟫*(⟪op B v,w⟫/⟪op B w,w⟫*⟪op B w,w⟫) =
      ⟪op B v,w⟫/⟪op B w,w⟫*⟪op B v,w⟫ := by rw [div_mul_cancel₀ _ p.ne']
  rw [e] at n
  have n' : ⟪op B v,w⟫/⟪op B w,w⟫*⟪op B v,w⟫ ≤ ⟪op B v,v⟫ := by linarith
  rwa [div_mul_eq_mul_div,div_le_iff₀ p,← pow_two] at n'

/-- The second derivative of the logarithm of the quotient, along a suitable
change of the vector. -/
theorem quotient_line {P R P₁ P₂ R₁ R₂ : Form J} (hP : P ∈ Pos J) (hR : R ∈ Pos J) {l : ℝ}
    {v : E} (v0 : v ≠ 0) (ev : op P v = l • op R v) (le : ∀ w, ⟪op P w,w⟫ ≤ l*⟪op R w,w⟫) :
    ∃ w : E, (⟪op P₂ v,v⟫-⟪op (inv P) (op P₁ v),op P₁ v⟫)/⟪op P v,v⟫-
      (⟪op R₂ v,v⟫-⟪op (inv R) (op R₁ v),op R₁ v⟫)/⟪op R v,v⟫ ≤
        ((⟪op P₂ v,v⟫+4*⟪op P₁ v,w⟫+2*⟪op P w,w⟫)/⟪op P v,v⟫-
          ((⟪op P₁ v,v⟫+2*⟪op P v,w⟫)/⟪op P v,v⟫)^2)-
        ((⟪op R₂ v,v⟫+4*⟪op R₁ v,w⟫+2*⟪op R w,w⟫)/⟪op R v,v⟫-
          ((⟪op R₁ v,v⟫+2*⟪op R v,w⟫)/⟪op R v,v⟫)^2) := by
  set a := op (inv P) (op P₁ v) with ha
  set b := op (inv R) (op R₁ v) with hb
  have Pa : op P₁ v = op P a := (Pos.right hP _).symm
  have Rb : op R₁ v = op R b := (Pos.right hR _).symm
  have p := hP v v0
  have q := hR v v0
  have pq : ⟪op P v,v⟫ = l*⟪op R v,v⟫ := by rw [ev,real_inner_smul_left]
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [← pq]; exact p) q.le
  refine ⟨(-(1/2) : ℝ) • b,?_⟩
  rw [Pa,Rb,form_smul,form_smul]
  simp only [real_inner_smul_right]
  have s₁ : ⟪op R b,v⟫+2*(-(1/2)*⟪op R v,b⟫) = 0 := by rw [sa' R v b]; ring
  have s₂ : ⟪op P a,v⟫+2*(-(1/2)*⟪op P v,b⟫) = ⟪op P (a-b),v⟫ := by
    rw [sa' P v b,map_sub,inner_sub_left]; ring
  have s₃ : ⟪op P (a-b),a-b⟫ = ⟪op P a,a⟫-2*⟪op P a,b⟫+⟪op P b,b⟫ := by
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,sa' P b a]; ring
  have cs := cauchy hP (a-b) v
  have k₁ : (⟪op P (a-b),v⟫/⟪op P v,v⟫)^2 ≤ ⟪op P (a-b),a-b⟫/⟪op P v,v⟫ := by
    rw [div_pow,div_le_div_iff₀ (by positivity) p]
    calc ⟪op P (a-b),v⟫^2*⟪op P v,v⟫ ≤ ⟪op P (a-b),a-b⟫*⟪op P v,v⟫*⟪op P v,v⟫ :=
          mul_le_mul_of_nonneg_right cs p.le
      _ = _ := by ring
  have k₂ : ⟪op P b,b⟫/⟪op P v,v⟫ ≤ ⟪op R b,b⟫/⟪op R v,v⟫ := by
    rw [pq,div_le_div_iff₀ (by positivity) q]
    calc ⟪op P b,b⟫*⟪op R v,v⟫ ≤ l*⟪op R b,b⟫*⟪op R v,v⟫ := mul_le_mul_of_nonneg_right (le b) q.le
      _ = _ := by ring
  rw [s₁,s₂,zero_div,real_inner_comm (op P a) a,real_inner_comm (op R b) b]
  rw [s₃] at k₁
  have e₁ : (⟪op P₂ v,v⟫+4*(-(1/2)*⟪op P a,b⟫)+2*((-(1/2))^2*⟪op P b,b⟫))/⟪op P v,v⟫ =
      (⟪op P₂ v,v⟫-⟪op P a,a⟫)/⟪op P v,v⟫+(⟪op P a,a⟫-2*⟪op P a,b⟫+⟪op P b,b⟫)/⟪op P v,v⟫-
        1/2*(⟪op P b,b⟫/⟪op P v,v⟫) := by ring
  have e₂ : (⟪op R₂ v,v⟫+4*(-(1/2)*⟪op R b,b⟫)+2*((-(1/2))^2*⟪op R b,b⟫))/⟪op R v,v⟫ =
      (⟪op R₂ v,v⟫-⟪op R b,b⟫)/⟪op R v,v⟫-1/2*(⟪op R b,b⟫/⟪op R v,v⟫) := by ring
  rw [e₁,e₂]
  linarith
end Form

open Form

section Points
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {h : W → Form J} {U : Set W}

/-- The logarithm of the quotient of the values at two points. -/
def quot (h : W → Form J) (x y : W) (v : E) : ℝ := Real.log ⟪op (h x) v,v⟫-Real.log ⟪op (h y) v,v⟫

/-- Its largest value. -/
def spreadL (h : W → Form J) (x y : W) : ℝ := sSup (quot h x y '' sphere 0 1)

theorem quot_smul (pos : ∀ x ∈ U, h x ∈ Pos J) {x y : W} (hx : x ∈ U) (hy : y ∈ U) {v : E}
    (v0 : v ≠ 0) {r : ℝ} (r0 : r ≠ 0) : quot h x y (r • v) = quot h x y v := by
  have p := pos x hx v v0
  have q := pos y hy v v0
  rw [quot,quot,form_smul,form_smul,Real.log_mul (by positivity) p.ne',
    Real.log_mul (by positivity) q.ne']
  ring

theorem quot_cont (cont : ContinuousOn h U) (pos : ∀ x ∈ U, h x ∈ Pos J) :
    ContinuousOn (fun z : (W × W) × E => quot h z.1.1 z.1.2 z.2) ((U ×ˢ U) ×ˢ sphere 0 1) := by
  have v0 : ∀ v ∈ sphere (0 : E) 1, v ≠ 0 := fun v hv => by
    have : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    exact norm_ne_zero_iff.mp (by rw [this]; exact one_ne_zero)
  have key : ∀ f : (W × W) × E → W, ContinuousOn f ((U ×ˢ U) ×ˢ sphere 0 1) →
      MapsTo f ((U ×ˢ U) ×ˢ sphere 0 1) U → ContinuousOn
        (fun z : (W × W) × E => Real.log ⟪op (h (f z)) z.2,z.2⟫) ((U ×ˢ U) ×ˢ sphere 0 1) :=
    fun f cf mf => ContinuousOn.log (ContinuousOn.inner (𝕜 := ℝ)
      ((op.continuous.comp_continuousOn (cont.comp cf mf)).clm_apply continuousOn_snd)
        continuousOn_snd) fun z hz => (pos _ (mf hz) _ (v0 _ hz.2)).ne'
  exact (key _ continuousOn_fst.fst fun z hz => hz.1.1).sub
    (key _ continuousOn_fst.snd fun z hz => hz.1.2)

section Sup
variable [Nontrivial E] (cont : ContinuousOn h U) (pos : ∀ x ∈ U, h x ∈ Pos J)
include cont pos

theorem spreadL_att {x y : W} (hx : x ∈ U) (hy : y ∈ U) : ∃ v : E, v ≠ 0 ∧
    spreadL h x y = quot h x y v ∧ ∀ w : E, w ≠ 0 → quot h x y w ≤ quot h x y v := by
  have c : ContinuousOn (fun v : E => quot h x y v) (sphere 0 1) :=
    ContinuousOn.comp (g := fun z : (W × W) × E => quot h z.1.1 z.1.2 z.2)
      (f := fun v : E => ((x,y),v)) (quot_cont cont pos)
        (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨⟨hx,hy⟩,hv⟩
  obtain ⟨v,hv,e,le⟩ := (isCompact_sphere (0 : E) 1).exists_sSup_image_eq_and_ge
    (NormedSpace.sphere_nonempty.mpr zero_le_one) c
  have nv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  refine ⟨v,norm_ne_zero_iff.mp (by rw [nv]; exact one_ne_zero),e,fun w w0 => ?_⟩
  have pw : 0 < ‖w‖ := norm_pos_iff.mpr w0
  rw [← quot_smul pos hx hy w0 (inv_ne_zero pw.ne')]
  exact le _ (mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pw.ne']))

theorem quot_le {x y : W} (hx : x ∈ U) (hy : y ∈ U) {v : E} (v0 : v ≠ 0) :
    quot h x y v ≤ spreadL h x y := by
  obtain ⟨w,-,e,le⟩ := spreadL_att cont pos hx hy
  rw [e]; exact le v v0

theorem spreadL_le {x y : W} (hx : x ∈ U) (hy : y ∈ U) {M : ℝ}
    (hM : ∀ v : E, v ≠ 0 → quot h x y v ≤ M) : spreadL h x y ≤ M := by
  obtain ⟨w,w0,e,-⟩ := spreadL_att cont pos hx hy
  rw [e]; exact hM w w0

theorem spreadL_cont : ContinuousOn (fun p : W × W => spreadL h p.1 p.2) (U ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have c : Continuous fun z : ↥(U ×ˢ U) × ↥(sphere (0 : E) 1) => quot h z.1.1.1 z.1.1.2 z.2.1 :=
    ContinuousOn.comp_continuous (g := fun z : (W × W) × E => quot h z.1.1 z.1.2 z.2)
      (f := fun z : ↥(U ×ˢ U) × ↥(sphere (0 : E) 1) => (z.1.1,z.2.1)) (quot_cont cont pos)
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)) fun z => ⟨z.1.2,z.2.2⟩
  have s := (isCompact_univ (X := ↥(sphere (0 : E) 1))).continuous_sSup
    (f := fun (p : ↥(U ×ˢ U)) (v : ↥(sphere (0 : E) 1)) => quot h p.1.1 p.1.2 v.1) c
  refine s.congr fun p => ?_
  change _ = sSup (quot h p.1.1 p.1.2 '' sphere 0 1)
  rw [image_univ]
  exact congrArg sSup (by ext r; simp)
end Sup

/-- The tension of a family of metrics, for the operator with coefficients `q`. -/
def Tame (h : W → Form J) (x : W) (q : W →L[ℝ] W) (F : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (ξ : κ → W), Frame q ξ → ∀ v,
    |∑ k, (⟪op (hess h x (ξ k) (ξ k)) v,v⟫-⟪op (inv (h x)) (op (fderiv ℝ h x (ξ k)) v),
      op (fderiv ℝ h x (ξ k)) v⟫)| ≤ F*⟪op (h x) v,v⟫

/-- The largest quotient is a subsolution of two points. -/
theorem spreadL_coupled [Nontrivial E] {a : W → W →L[ℝ] W} (oU : IsOpen U)
    (sm : ContDiffOn ℝ ∞ h U) (pos : ∀ x ∈ U, h x ∈ Pos J) {F : ℝ}
    (ten : ∀ x ∈ U, Tame h x (a x) F) {c : W} {r : ℝ} (sub : ball c r ⊆ U) :
    Coupled a (spreadL h) c r (2*F) := by
  intro x hx y hy _ κ _ ξ η hξ hη Φ b s e0 near T
  have hxU := sub hx
  have hyU := sub hy
  have px := pos x hxU
  have py := pos y hyU
  obtain ⟨v,v0,ev,le⟩ := spreadL_att sm.continuousOn pos hxU hyU
  have p := px v v0
  have q := py v v0
  set l := ⟪op (h x) v,v⟫/⟪op (h y) v,v⟫ with hl
  have l0 : 0 < l := div_pos p q
  have quotient : ∀ w, ⟪op (h x) w,w⟫ ≤ l*⟪op (h y) w,w⟫ := fun w => by
    rcases eq_or_ne w 0 with rfl | w0
    · simp
    have p' := px w w0
    have q' := py w w0
    have := le w w0
    rw [quot,quot,← Real.log_div p'.ne' q'.ne',← Real.log_div p.ne' q.ne',
      Real.log_le_log_iff (div_pos p' q') (div_pos p q)] at this
    exact (div_le_iff₀ q').mp this
  have par : op (h x) v = l • op (h y) v := by
    have z : op (l • h y-h x) v = 0 := null (fun w => by
      rw [op_sub,op_smul,inner_sub_left,real_inner_smul_left]; linarith [quotient w]) (by
      rw [op_sub,op_smul,inner_sub_left,real_inner_smul_left,hl,div_mul_cancel₀ _ q.ne',sub_self])
    rw [op_sub,op_smul] at z
    exact (sub_eq_zero.mp z).symm
  choose w hw using fun k => quotient_line (P₁ := fderiv ℝ h x (ξ k)) (P₂ := hess h x (ξ k) (ξ k))
    (R₁ := fderiv ℝ h y (η k)) (R₂ := hess h y (η k) (η k)) px py v0 par quotient
  -- the comparison along each pair of lines
  have line : ∀ k, (⟪op (hess h x (ξ k) (ξ k)) v,v⟫-⟪op (inv (h x)) (op (fderiv ℝ h x (ξ k)) v),
      op (fderiv ℝ h x (ξ k)) v⟫)/⟪op (h x) v,v⟫-(⟪op (hess h y (η k) (η k)) v,v⟫-
        ⟪op (inv (h y)) (op (fderiv ℝ h y (η k)) v),op (fderiv ℝ h y (η k)) v⟫)/
          ⟪op (h y) v,v⟫ ≤ s k := by
    intro k
    refine (hw k).trans ?_
    have T₁ := (twice_move (twice_line (smooth_at oU sm hxU 2) (ξ k)) v (w k)).log (by
      simpa using p.ne')
    have T₂ := (twice_move (twice_line (smooth_at oU sm hyU 2) (η k)) v (w k)).log (by
      simpa using q.ne')
    have T₃ := T₁.sub T₂
    simp only [zero_smul,add_zero] at T₃
    refine (T₃.le_of_touch (T k) ?_ ?_).2
    · simp only [zero_smul,add_zero]
      rw [e0,ev]; rfl
    · have c₁ : Tendsto (fun t : ℝ => (x+t • ξ k,y+t • η k)) (𝓝 0) (𝓝 (x,y)) := by
        have : Continuous fun t : ℝ => (x+t • ξ k,y+t • η k) := by fun_prop
        simpa using this.tendsto 0
      have c₂ : ∀ᶠ t : ℝ in 𝓝 0, v+t • w k ≠ 0 := by
        have : Continuous fun t : ℝ => v+t • w k := by fun_prop
        exact this.continuousAt.eventually_ne (by simpa using v0)
      filter_upwards [c₁.eventually near,c₂,c₁.eventually ((oU.prod oU).mem_nhds
        (show (x,y) ∈ U ×ˢ U from ⟨hxU,hyU⟩))] with t h₁ h₂ h₃
      exact (quot_le sm.continuousOn pos h₃.1 h₃.2 h₂).trans h₁
  have t₁ := (abs_le.mp (ten x hxU κ ξ hξ v)).1
  have t₂ := (abs_le.mp (ten y hyU κ η hη v)).2
  have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => line k
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div] at sum
  have u₁ : -F ≤ (∑ k, (⟪op (hess h x (ξ k) (ξ k)) v,v⟫-⟪op (inv (h x))
      (op (fderiv ℝ h x (ξ k)) v),op (fderiv ℝ h x (ξ k)) v⟫))/⟪op (h x) v,v⟫ := by
    rw [le_div_iff₀ p]; linarith
  have u₂ : (∑ k, (⟪op (hess h y (η k) (η k)) v,v⟫-⟪op (inv (h y))
      (op (fderiv ℝ h y (η k)) v),op (fderiv ℝ h y (η k)) v⟫))/⟪op (h y) v,v⟫ ≤ F := by
    rw [div_le_iff₀ q]; exact t₂
  linarith

/-- The values of the metric at nearby points. -/
theorem quotient_bound [Nontrivial E] {a : W → W →L[ℝ] W} (oU : IsOpen U)
    (sm : ContDiffOn ℝ ∞ h U) (pos : ∀ x ∈ U, h x ∈ Pos J) {F M Λ : ℝ} (F0 : 0 ≤ F) (M0 : 0 ≤ M)
    (ten : ∀ x ∈ U, Tame h x (a x) F) {c : W} {r : ℝ} (r0 : 0 < r) (sub : closedBall c r ⊆ U)
    (calm : Calm a c r Λ) (bd : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ∀ v : E, v ≠ 0 →
      quot h x y v ≤ M) {x : W} (hx : x ∈ closedBall c r) (w : E) :
    ⟪op (h x) w,w⟫ ≤ Real.exp ((4*r*F+(40*finrank ℝ W+4)*M/r)*‖x-c‖)*⟪op (h c) w,w⟫ := by
  have cc : c ∈ closedBall c r := mem_closedBall_self r0.le
  rcases eq_or_ne w 0 with rfl | w0
  · simp
  have D := doubling (L := spreadL h) calm r0 M0 (by positivity : 0 ≤ 2*F)
    ((spreadL_cont sm.continuousOn pos).mono (prod_mono sub sub))
    (fun z hz => spreadL_le sm.continuousOn pos (sub hz) (sub hz) fun v _ => (sub_self _).le)
    (fun x hx y hy => spreadL_le sm.continuousOn pos (sub hx) (sub hy) (bd x hx y hy))
    (spreadL_coupled oU sm pos ten (ball_subset_closedBall.trans sub)) x hx
  have q := (quot_le sm.continuousOn pos (sub hx) (sub cc) w0).trans D
  have p₁ := pos x (sub hx) w w0
  have p₂ := pos c (sub cc) w w0
  rw [quot,sub_le_iff_le_add] at q
  have := Real.exp_le_exp.mpr q
  rw [Real.exp_log p₁,Real.exp_add,Real.exp_log p₂] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring

/-- The gradient of the metric at the centre. -/
theorem quotient_deriv {c : W} {r K : ℝ} (r0 : 0 < r) (d : DifferentiableAt ℝ h c)
    (bd : ∀ x ∈ closedBall c r, ∀ w, ⟪op (h x) w,w⟫ ≤ Real.exp (K*‖x-c‖)*⟪op (h c) w,w⟫) (ζ : W)
    (w : E) : |⟪op (fderiv ℝ h c ζ) w,w⟫| ≤ K*‖ζ‖*⟪op (h c) w,w⟫ := by
  have one : ∀ ζ : W, ⟪op (fderiv ℝ h c ζ) w,w⟫ ≤ K*‖ζ‖*⟪op (h c) w,w⟫ := by
    intro ζ
    let ℓ : Form J →L[ℝ] ℝ := ((innerSL ℝ).flip w).comp ((ContinuousLinearMap.apply ℝ E w).comp op)
    have l : HasDerivAt (fun t : ℝ => c+t • ζ) ζ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add c
    have d₁ : HasDerivAt (fun t : ℝ => ⟪op (h (c+t • ζ)) w,w⟫) ⟪op (fderiv ℝ h c ζ) w,w⟫ 0 := by
      have dc : HasFDerivAt h (fderiv ℝ h c) (c+(0 : ℝ) • ζ) := by
        rw [zero_smul,add_zero]; exact d.hasFDerivAt
      exact ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasFDerivAt.comp_hasDerivAt (0 : ℝ) dc l)
    have d₂ : HasDerivAt (fun t : ℝ => Real.exp (K*(t*‖ζ‖))*⟪op (h c) w,w⟫)
        (K*‖ζ‖*⟪op (h c) w,w⟫) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const ‖ζ‖).const_mul K).exp).mul_const ⟪op (h c) w,w⟫
      simpa using this
    have s := (hasDerivAt_iff_tendsto_slope.mp (d₂.sub d₁)).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖ζ‖ ≤ r := by
      have : Tendsto (fun t : ℝ => t*‖ζ‖) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => t*‖ζ‖ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (this.eventually (gt_mem_nhds r0)).mono fun t ht => ht.le
    have n := ge_of_tendsto s (b := 0) (by
      filter_upwards [small,self_mem_nhdsWithin] with t ht (pt : 0 < t)
      have nt : ‖c+t • ζ-c‖ = t*‖ζ‖ := by
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pt]
      have := bd (c+t • ζ) (mem_closedBall_iff_norm.mpr (by rw [nt]; exact ht)) w
      rw [nt] at this
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith)
      simp only [Pi.sub_apply,zero_mul,mul_zero,Real.exp_zero,one_mul,zero_smul,add_zero,sub_self,
        sub_zero]
      linarith)
    linarith
  have h₁ := one ζ
  have h₂ := one (-ζ)
  rw [map_neg,op_neg,inner_neg_left,norm_neg] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩
end Points

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
