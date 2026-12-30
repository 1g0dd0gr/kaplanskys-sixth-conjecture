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

public import LeanK6.Rigidity.HarmonicForms.Unfold
public import LeanK6.Rigidity.HarmonicForms.MetricAtlas
public import LeanK6.Rigidity.HarmonicForms.Existence

@[expose] public section

set_option autoImplicit false

/-! §4.1. Invariant one-forms on a Kähler manifold with a proper cocompact
action. A one-form is recorded in all normal charts. Its divergence is
computed at the centres of these charts, and vanishes if it is
nonnegative. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)

/-- An invariant one-form, read in the normal charts. -/
structure OneForm where
  val : X → K.E → K.E →L[ℝ] ℝ
  smooth : ∀ p, ContDiffOn ℝ ∞ (val p) (ball 0 (K.r p))
  law : ∀ p q (g : Γ), ∀ y ∈ ball (0 : K.E) (K.r q), ∀ φ : K.E → K.E,
    (∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) → φ y ∈ ball (0 : K.E) (K.r p) → (∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) →
      val q y = (val p (φ y)).comp (fderiv ℝ φ y)

variable {K}

/-- The divergence, at the centre of a normal chart. -/
def OneForm.div (Y : K.OneForm) (p : X) : ℝ :=
  ∑ k, fderiv ℝ (Y.val p) 0 (stdOrthonormalBasis ℝ K.E k) (stdOrthonormalBasis ℝ K.E k)

theorem re_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (re S) = re (ContinuousLinearMap.adjoint S) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_def,real_inner_def]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left S w v).symm

theorem det_of_inj {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {T : W →L[ℝ] W} (h : ∀ v, T v = 0 → v = 0) : T.det ≠ 0 := by
  have k : LinearMap.ker T.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr h
  exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).mpr k)).ne_zero

variable (s : K.Scale)

/-- The inverse metric in a small chart. -/
def Scale.metric (q : X) (x : K.E) : K.E →L[ℝ] K.E := (s.δ q ^ 2)⁻¹ • re (K.a q (s.δ q • x))

theorem Scale.metric_det {q : X} {x : K.E} (hx : x ∈ ball (0 : K.E) 4) :
    (s.metric q x).det ≠ 0 := by
  refine det_of_inj fun v hv => ?_
  by_contra v0
  have p := K.posdef q _ (s.mem (by norm_num) hx) v v0
  have hv' : ((s.δ q ^ 2)⁻¹ : ℝ) • K.a q (s.δ q • x) v = 0 := hv
  have : K.a q (s.δ q • x) v = 0 :=
    (smul_eq_zero.mp hv').resolve_left (inv_ne_zero (pow_pos (s.pos q) 2).ne')
  rw [this,inner_zero_left] at p
  exact lt_irrefl _ p

theorem Scale.maps (q : X) : MapsTo (fun x : K.E => s.δ q • x) (ball 0 4) (ball 0 (K.r q)) :=
  fun _ hx => s.mem (by norm_num) hx

theorem Scale.metric_smooth (q : X) : ContDiffOn ℝ ∞ (s.metric q) (ball 0 4) :=
  ((K.re_smooth q).comp (contDiff_const_smul (s.δ q)).contDiffOn (s.maps q)).const_smul _

/-- A one-form in a small chart. -/
def Scale.form (Y : K.OneForm) (q : X) (x : K.E) : K.E →L[ℝ] ℝ := s.δ q • Y.val q (s.δ q • x)

theorem Scale.form_smooth (Y : K.OneForm) (q : X) : ContDiffOn ℝ ∞ (s.form Y q) (ball 0 4) :=
  ((Y.smooth q).comp (contDiff_const_smul (s.δ q)).contDiffOn (s.maps q)).const_smul _

/-- The scaling as a holomorphic map. -/
theorem scaling (δ : ℝ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ContDiff ℂ ∞ (fun x : E => δ • x) := by
  have : (fun x : E => δ • x) = fun x => (δ : ℂ) • x := funext fun x => (Complex.coe_smul δ x).symm
  rw [this]; exact contDiff_const_smul _

theorem fderiv_scaled {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ} {f : K.E → V}
    {x : K.E} (h : DifferentiableAt ℝ f (δ • x)) :
    fderiv ℝ (fun z => f (δ • z)) x = δ • fderiv ℝ f (δ • x) := by
  have m : HasFDerivAt (fun z : K.E => δ • z) (δ • ContinuousLinearMap.id ℝ K.E) x :=
    (hasFDerivAt_id x).const_smul δ
  have c := (h.hasFDerivAt.comp x m).fderiv
  refine c.trans ?_
  rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id]

/-- The change of small charts for the metric and for a one-form. -/
theorem Scale.form_change (Y : K.OneForm) (p q : X) (g : Γ) {x y : K.E}
    (hx : x ∈ ball (0 : K.E) 4) (hy : y ∈ ball (0 : K.E) 4)
    (h : K.c q (s.δ q • y) = g • K.c p (s.δ p • x)) :
    ∃ (φ : K.E → K.E) (N : Set K.E), IsOpen N ∧ y ∈ N ∧ N ⊆ ball 0 4 ∧ φ y = x ∧
      ContDiffOn ℝ ∞ φ N ∧ MapsTo φ N (ball 0 4) ∧
      (∀ z ∈ N, K.c q (s.δ q • z) = g • K.c p (s.δ p • φ z)) ∧
      ∀ z ∈ N, s.metric p (φ z) =
          fderiv ℝ φ z*(s.metric q z*ContinuousLinearMap.adjoint (fderiv ℝ φ z)) ∧
        s.form Y q z = (s.form Y p (φ z)).comp (fderiv ℝ φ z) := by
  obtain ⟨φ,N,oN,yN,sN,φy,sφ,mφ,eq,law⟩ := s.scaled_change p q g hx hy h
  refine ⟨φ,N,oN,yN,sN,φy,sφ.restrict_scalars ℝ,mφ,eq,fun z hz => ?_⟩
  have hp := s.pos p
  have hq := s.pos q
  have sz : ContDiffAt ℂ ∞ φ z := sφ.contDiffAt (oN.mem_nhds hz)
  have d : fderiv ℝ φ z = re (fderiv ℂ φ z) :=
    (fderiv_holo (sz.of_le (by norm_num))).self_of_nhds
  constructor
  · have l := law z hz
    rw [d,re_adjoint,Scale.metric,Scale.metric]
    have e : re (K.a p (s.δ p • φ z)) = (s.δ p ^ 2/s.δ q ^ 2) • re ((fderiv ℂ φ z).comp
        ((K.a q (s.δ q • z)).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z)))) := by
      rw [← l,smul_smul]
      have : s.δ p ^ 2/s.δ q ^ 2*(s.δ q ^ 2/s.δ p ^ 2) = 1 := by field_simp
      rw [this,one_smul]
    rw [e,smul_smul]
    have c : (s.δ p ^ 2)⁻¹*(s.δ p ^ 2/s.δ q ^ 2) = (s.δ q ^ 2)⁻¹ := by field_simp
    rw [c,smul_mul_assoc,mul_smul_comm]; rfl
  · let φ' : K.E → K.E := fun w => s.δ p • φ ((s.δ q)⁻¹ • w)
    have b : (s.δ q)⁻¹ • s.δ q • z = z := inv_smul_smul₀ hq.ne' z
    have c : Tendsto (fun w : K.E => (s.δ q)⁻¹ • w) (𝓝 (s.δ q • z)) (𝓝 z) := by
      have := (continuous_const_smul (s.δ q)⁻¹).tendsto (s.δ q • z)
      rwa [b] at this
    have s' : ∀ᶠ w in 𝓝 (s.δ q • z), ContDiffAt ℂ ∞ φ' w := by
      filter_upwards [c.eventually (oN.mem_nhds hz)] with w hw
      exact (scaling (s.δ p)).contDiffAt.comp _ ((sφ.contDiffAt (oN.mem_nhds hw)).comp _
        (scaling (s.δ q)⁻¹).contDiffAt)
    have e' : ∀ᶠ w in 𝓝 (s.δ q • z), K.c q w = g • K.c p (φ' w) := by
      filter_upwards [c.eventually (oN.mem_nhds hz)] with w hw
      have := eq _ hw
      rwa [smul_inv_smul₀ hq.ne'] at this
    have l := Y.law p q g _ (s.maps q (sN hz)) φ' s' (by
      change s.δ p • φ ((s.δ q)⁻¹ • s.δ q • z) ∈ _
      rw [b]; exact s.maps p (mφ hz)) e'
    have dφ : fderiv ℝ φ' (s.δ q • z) = (s.δ p*(s.δ q)⁻¹) • fderiv ℝ φ z := by
      have h₁ : DifferentiableAt ℝ φ ((s.δ q)⁻¹ • s.δ q • z) := by
        rw [b]; exact (sz.restrict_scalars ℝ).differentiableAt (by simp)
      have h₂ : DifferentiableAt ℝ (fun w => φ ((s.δ q)⁻¹ • w)) (s.δ q • z) :=
        h₁.comp _ (differentiableAt_id.const_smul _)
      have h₃ : fderiv ℝ φ' (s.δ q • z) =
          s.δ p • fderiv ℝ (fun w => φ ((s.δ q)⁻¹ • w)) (s.δ q • z) := fderiv_const_smul h₂ _
      rw [h₃,fderiv_scaled h₁,b,smul_smul]
    have v : φ' (s.δ q • z) = s.δ p • φ z := by
      change s.δ p • φ ((s.δ q)⁻¹ • s.δ q • z) = _
      rw [b]
    rw [Scale.form,Scale.form,l,dφ,v,ContinuousLinearMap.comp_smul,smul_smul,
      ContinuousLinearMap.smul_comp]
    congr 1
    field_simp

/-- The divergence in a small chart. -/
theorem Scale.form_div (Y : K.OneForm) (q p : X) (g : Γ) {x : K.E} (hx : x ∈ ball (0 : K.E) 4)
    (h : K.c q (s.δ q • x) = g • p) :
    trL K.E (fderiv ℝ (fun z => current (s.metric q z) (s.form Y q z)) x) =
      dens (s.metric q x)*Y.div p := by
  have hq := s.pos q
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have mq := s.maps q hx
  obtain ⟨φ,N,oN,yN,sN,φy,sφ,mφ,eq,law⟩ := K.change p q g 0 h0 _ mq (by rw [K.centre,h])
  let ψ : K.E → K.E := fun z => φ (s.δ q • z)
  have cm : Continuous fun z : K.E => s.δ q • z := continuous_const_smul _
  have nN : ∀ᶠ z in 𝓝 x, s.δ q • z ∈ N := cm.continuousAt.eventually (oN.mem_nhds yN)
  have sz : ∀ w ∈ N, ContDiffAt ℂ ∞ φ w := fun w hw => sφ.contDiffAt (oN.mem_nhds hw)
  have sψ : ContDiffAt ℝ 2 ψ x := by
    have : ContDiffAt ℂ ∞ ψ x := (sz _ yN).comp x (scaling (s.δ q)).contDiffAt
    exact (this.restrict_scalars ℝ).of_le (by norm_num)
  have ψ0 : ψ x = 0 := φy
  have dψ : ∀ z, s.δ q • z ∈ N → fderiv ℝ ψ z = s.δ q • re (fderiv ℂ φ (s.δ q • z)) := by
    intro z hz
    have := fderiv_scaled (K := K) (δ := s.δ q) (f := φ) (x := z)
      (((sz _ hz).restrict_scalars ℝ).differentiableAt (by simp))
    rw [(fderiv_holo ((sz _ hz).of_le (by norm_num))).self_of_nhds] at this
    exact this
  have ha : ∀ z, s.δ q • z ∈ N → re (K.a p (ψ z)) =
      fderiv ℝ ψ z*(s.metric q z*ContinuousLinearMap.adjoint (fderiv ℝ ψ z)) := by
    intro z hz
    rw [dψ z hz,map_smul,re_adjoint,Scale.metric,law _ hz,smul_mul_smul_comm,smul_mul_smul_comm]
    have : s.δ q*((s.δ q ^ 2)⁻¹*s.δ q) = 1 := by field_simp
    rw [this,one_smul]; rfl
  have b1 : re (K.a p (ψ x)) = 1 := by rw [ψ0,K.one]; rfl
  have b2 : HasFDerivAt (fun w => re (K.a p w)) (0 : K.E →L[ℝ] K.E →L[ℝ] K.E) (ψ x) := by
    rw [ψ0]
    have d := (((K.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt
      (by simp)).hasFDerivAt
    rw [K.flat] at d
    exact ((ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).hasFDerivAt.comp 0 d).congr_fderiv
      (ContinuousLinearMap.comp_zero _)
  have hY : DifferentiableAt ℝ (Y.val p) (ψ x) := by
    rw [ψ0]
    exact ((Y.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  have dZ : DifferentiableAt ℝ (fun z => current (s.metric q z) (s.form Y q z)) x := by
    have h₁ := (s.metric_smooth q).contDiffAt (isOpen_ball.mem_nhds hx)
    have h₂ := (s.form_smooth Y q).contDiffAt (isOpen_ball.mem_nhds hx)
    have h₃ : ContDiffAt ℝ ∞ (fun z => dens (s.metric q z)) x :=
      (dens_smooth (s.metric_det hx)).comp x h₁
    exact (h₃.smul (h₁.clm_apply ((sharp K.E).contDiff.contDiffAt.comp x h₂))).differentiableAt
      (by simp)
  have e := current_div (ψ := ψ) (A := s.metric q) (b := fun w => re (K.a p w))
    (y := s.form Y q) (Y := Y.val p) sψ ((ha x yN).symm.trans b1) (nN.mono ha) (by
      filter_upwards [nN] with z hz
      rw [Scale.form,dψ z hz,Y.law p q g _ (sN hz) φ
        (by filter_upwards [oN.mem_nhds hz] with w hw using sz w hw) (mφ hz)
        (by filter_upwards [oN.mem_nhds hz] with w hw using eq w hw),
        (fderiv_holo ((sz _ hz).of_le (by norm_num))).self_of_nhds,
        ContinuousLinearMap.comp_smul]) b1 b2 hY dZ
  rw [e,ψ0]; rfl

theorem OneForm.div_inv (Y : K.OneForm) (g : Γ) (p : X) : Y.div (g • p) = Y.div p := by
  obtain ⟨s⟩ := K.exists_scale
  have h0 : (0 : K.E) ∈ ball 0 4 := mem_ball_self (by norm_num)
  have c : K.c (g • p) (s.δ (g • p) • 0) = g • p := by rw [smul_zero,K.centre]
  have h₁ := s.form_div Y (g • p) p g h0 c
  have h₂ := s.form_div Y (g • p) (g • p) 1 h0 (by rw [c,one_smul])
  exact mul_left_cancel₀ (dens_pos (s.metric_det h0)).ne' (h₂.symm.trans h₁)

/-- The centre of a chart of the net. -/
def Scale.centre (i : s.net.ι) : X := Subtype.val (p := fun q => q ∈ s.exists_cover.choose) i

/-- The vector density of a one-form in the charts of the net. -/
def Scale.current (Y : K.OneForm) : s.net.Current where
  D i x := dens (s.metric (s.centre i) x)
  Z i x := Elliptic.current (s.metric (s.centre i) x) (s.form Y (s.centre i) x)
  f := Y.div
  pos i x hx := dens_pos (s.metric_det hx)
  sD i := fun x hx => ((dens_smooth (s.metric_det hx)).comp x
    ((s.metric_smooth (s.centre i)).contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  sZ i := by
    have h₃ : ContDiffOn ℝ ∞ (fun z => dens (s.metric (s.centre i) z)) (ball 0 4) := fun x hx =>
      ((dens_smooth (s.metric_det hx)).comp x
        ((s.metric_smooth (s.centre i)).contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
    exact h₃.smul ((s.metric_smooth (s.centre i)).clm_apply
      ((sharp K.E).contDiff.comp_contDiffOn (s.form_smooth Y (s.centre i))))
  inv := Y.div_inv
  div i x hx := s.form_div Y (s.centre i) _ 1 hx (one_smul _ _).symm
  law i j g x hx y hy h := by
    obtain ⟨φ,N,oN,yN,sN,φy,sφ,mφ,eq,law⟩ := s.form_change Y (s.centre i) (s.centre j) g hx hy h
    refine ⟨φ,N,oN,yN,sN,φy,sφ,mφ,eq,fun z hz => ?_⟩
    obtain ⟨l₁,l₂⟩ := law z hz
    have S0 : (fderiv ℝ φ z).det ≠ 0 := fun h => by
      have := s.metric_det (q := (s.centre i)) (mφ hz)
      rw [l₁,det_mul',h,zero_mul] at this
      exact this rfl
    refine ⟨dens_change S0 l₁,?_⟩
    rw [l₂]
    exact current_change S0 l₁ _

/-- An invariant one-form with nonnegative divergence has divergence zero. -/
theorem OneForm.vanish (Y : K.OneForm) (h : ∀ p, 0 ≤ Y.div p) (p : X) : Y.div p = 0 := by
  obtain ⟨s⟩ := K.exists_scale
  exact (s.current Y).vanish h p

/-- The manifold is connected through the charts of the net. -/
theorem Scale.linked : s.net.Linked := by
  let _ := K.top
  have := K.conn
  intro S hS h
  have near : ∀ p, ∃ (g : Γ) (i : s.net.ι), ∃ x ∈ ball (0 : K.E) 1, g • s.net.c i x = p ∧
      ∀ᶠ p' in 𝓝 p, ∃ y ∈ ball (0 : K.E) 1, g • s.net.c i y = p' := by
    intro p
    obtain ⟨g,i,x,hx,e⟩ := s.net.cover p
    refine ⟨g,i,x,hx,e,?_⟩
    have hq := s.pos (s.centre i)
    have o : IsOpen (K.c (s.centre i) '' ball 0 (s.δ (s.centre i))) := K.image _ _
      (ball_subset_ball (by have := s.ten (s.centre i); linarith)) isOpen_ball
    refine mem_of_superset ((o.preimage (K.smul_cont g⁻¹)).mem_nhds ?_) ?_
    · refine ⟨s.δ (s.centre i) • x,?_,by rw [← e]; exact (inv_smul_smul g _).symm⟩
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq]
      exact mul_lt_of_lt_one_right hq hx
    · rintro p' ⟨w,hw,ew⟩
      refine ⟨(s.δ (s.centre i))⁻¹ • w,?_,?_⟩
      · rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_lt_one₀ hq]
        exact hw
      · change g • K.c (s.centre i) (s.δ (s.centre i) • (s.δ (s.centre i))⁻¹ • w) = p'
        rw [smul_inv_smul₀ hq.ne',ew]
        exact smul_inv_smul g p'
  refine IsClopen.eq_univ ⟨⟨?_⟩,?_⟩ hS
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨g,i,x,hx,rfl,n⟩ := near p
    filter_upwards [n] with p' ⟨y,hy,e⟩ hS
    exact hp (h g i y hy x hx (by rw [e]; exact hS))
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨g,i,x,hx,rfl,n⟩ := near p
    filter_upwards [n] with p' ⟨y,hy,e⟩
    rw [← e]
    exact h g i x hx y hy hp

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
