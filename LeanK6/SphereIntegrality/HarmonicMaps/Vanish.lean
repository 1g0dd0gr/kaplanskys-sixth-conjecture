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

public import LeanK6.SphereIntegrality.HarmonicMaps.Curvature
public import LeanK6.SphereIntegrality.HarmonicMaps.Total

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The sheets are pluriharmonic

The integrals of the two divergences are zero for each cutoff. The lemma of
Fatou bounds the square of the second derivatives, and dominated convergence
gives that the part of type (1,1) vanishes almost everywhere, hence everywhere
(`SheetMap.pluri`). -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Module Metric Coincide MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

theorem sharp_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (l : E →L[ℝ] ℝ) : ‖sharp E l‖ ≤ ‖l‖ := by
  have h : ‖sharp E l‖^2 ≤ ‖l‖*‖sharp E l‖ := by
    rw [← real_inner_self_eq_norm_sq,sharp_inner]
    exact (le_abs_self _).trans (l.le_opNorm _)
  rcases eq_or_lt_of_le (norm_nonneg (sharp E l)) with h0 | h0
  · rw [← h0]; exact l.opNorm_nonneg
  · exact le_of_mul_le_mul_right (by rw [← pow_two]; exact h) h0

/-- The part of type (1,1) in other coordinates. -/
theorem levi_pull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {φ : E → E} {z : E} {Q : E → ℝ}
    (hφ : ContDiffAt ℂ ∞ φ z) (s : ContDiffAt ℝ ∞ Q (φ z)) (v x : E) : levi (Q ∘ φ) z v x = levi Q (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z x) := by
  have rφ : ContDiffAt ℝ ∞ φ z := hφ.restrict_scalars ℝ
  have c : ∀ v, fderiv ℝ φ z (Complex.I•v) = Complex.I•fderiv ℝ φ z v := fun v => by
    rw [(fderiv_holo (hφ.of_le two_inf)).self_of_nhds]; exact map_smul (fderiv ℂ φ z) _ _
  rw [levi_apply,levi_apply,hess_comp (s.of_le two_inf) (rφ.of_le two_inf),hess_comp (s.of_le two_inf) (rφ.of_le two_inf),hess_turn (hφ.of_le two_inf),map_neg,c,c]
  ring

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {N : ℕ}

namespace SheetMap
variable (S : SheetMap A N)

/-- All sheets are pluriharmonic at a point of a chart. -/
def Good (p : X) (z : A.E) : Prop := ∀ D, S.At p z D → ∀ l, levi (D.Q l) z = 0

theorem hub : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ p, ∃ h t : ℝ, 0 ≤ h ∧ 0 ≤ t ∧ (∀ δ : ℝ, δ ≠ 0 → |(S.flux δ).div p| ≤ C₁*h) ∧
    (∀ δ : ℝ, δ ≠ 0 → 0 ≤ (S.grad δ).div p+C₂) ∧ (∀ᶠ r : ℝ in atTop, h ≤ (S.grad r⁻¹).div p+C₂) ∧
      (∀ᶠ r : ℝ in atTop, (S.flux r⁻¹).div p = t) ∧ (t = 0 → S.Good p 0) := by
  obtain ⟨K,hK⟩ := exists_curv A
  obtain ⟨M,M0,hM⟩ := S.bdd
  obtain ⟨C,C0,hC,-⟩ := ridge_first (η := Fin N) (V := A.E)
  obtain ⟨C',C0',hC'⟩ := gr_first (η := Fin N)
  refine ⟨5*C,C'*(max K 0*M*M),by positivity,by positivity,fun p => ?_⟩
  have h0 : (0 : A.E) ∈ ball 0 (A.r p) := mem_ball_self (A.pos p)
  obtain ⟨D,f,hD,hf⟩ := S.pick p h0
  have db : fderiv ℝ (fun z => re (A.a p z)) 0 = 0 := by
    have d := (((A.smooth p).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    rw [A.flat] at d
    exact (((ContinuousLinearMap.restrictScalarsL ℂ A.E A.E ℝ ℝ).hasFDerivAt.comp 0 d).congr_fderiv (ContinuousLinearMap.comp_zero _)).fderiv
  obtain ⟨a₁,a₂,a₃,a₄⟩ := HarmonicMaps.hub (f := f) (b := fun z => re (A.a p z)) (S.smooth hD) (metric_smooth p h0) (by rw [A.one]; rfl) db (S.harm h0 hD) (S.inj hD)
    C0 C0' hC hC' ((hK p).trans (le_max_left K 0)) M0 ((pi_norm_le_iff_of_nonneg M0).mpr fun i => (sharp_norm _).trans (hM hD _))
  have e₁ : ∀ δ, (S.flux δ).div p = ∑ k, fderiv ℝ (fun x => D.cur f δ (re (A.a p x)) x) 0 (bas A.E k) (bas A.E k) := fun δ => by
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (S.flux δ).val p =ᶠ[𝓝 0] fun x => D.cur f δ (re (A.a p x)) x := (S.near δ p h0 hD hf).mono fun x hx => hx.2
    rw [this.fderiv_eq]
  have e₂ : ∀ δ, (S.grad δ).div p = ∑ k, hess (fun x => D.enr f δ (re (A.a p x)) x) 0 (bas A.E k) (bas A.E k) := fun δ => by
    refine Finset.sum_congr rfl fun k _ => ?_
    have : S.enr δ p =ᶠ[𝓝 0] fun x => D.enr f δ (re (A.a p x)) x := (S.near δ p h0 hD hf).mono fun x hx => hx.1
    rw [← hess_congr this]; rfl
  refine ⟨D.hh f 0,1/2*D.tt f 0,hh_nonneg,mul_nonneg (by norm_num) tt_nonneg,fun δ hδ => ?_,fun δ hδ => ?_,?_,?_,fun t0 D' hD' l => ?_⟩
  · rw [e₁]; exact a₁ δ hδ
  · rw [e₂]; exact a₂ δ hδ
  · simp_rw [e₂]; exact a₃
  · simp_rw [e₁]; exact a₄
  · obtain ⟨g,-,h₂,-⟩ := (S.refine h0 hD' 1 one_pos).self_of_nhds D hD
    rw [levi_sum (S.smooth hD) h₂]
    exact Finset.sum_eq_zero fun l' _ => tt_zero (by linarith) (S.pos hD) hf l'

/-- The part of type (1,1) vanishes almost everywhere. -/
theorem ae_good [MeasurableSpace A.E] [BorelSpace A.E] (w : Weights A) (i : w.ι) :
    ∀ᵐ x : A.E, w.wgt i x ≠ 0 → S.Good (A.c (w.q i) (w.δ i • x)) 0 := by
  obtain ⟨C₁,C₂,C0₁,C0₂,H⟩ := S.hub
  choose h t h0 t0 b₁ b₂ b₃ b₄ b₅ using H
  let c : w.ι → A.E → X := fun i x => A.c (w.q i) (w.δ i • x)
  have r0 : ∀ n : ℕ, ((n:ℝ)+1)⁻¹ ≠ 0 := fun n => by positivity
  have up : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let G : ℕ → w.ι → A.E → ℝ := fun n i x => w.wgt i x*((S.grad ((n:ℝ)+1)⁻¹).div (c i x)+C₂)
  let F : ℕ → w.ι → A.E → ℝ := fun n i x => w.wgt i x*(S.flux ((n:ℝ)+1)⁻¹).div (c i x)
  have Ge : ∀ n i, G n i = fun x => w.wgt i x*(S.grad ((n:ℝ)+1)⁻¹).div (c i x)+w.wgt i x*C₂ := fun n i => funext fun x => mul_add _ _ _
  have cG' : ∀ (Y : A.OneForm) i, Integrable fun x => w.wgt i x*Y.div (c i x) := fun Y i =>
    (w.div_cont Y i).integrable_of_hasCompactSupport (w.comp i).mul_right
  have cW : ∀ i, Integrable fun x => w.wgt i x*C₂ := fun i => ((w.cont i).integrable_of_hasCompactSupport (w.comp i)).mul_const _
  have cG : ∀ n i, Integrable (G n i) := fun n i => by rw [Ge]; exact (cG' _ i).add (cW i)
  have pG : ∀ n i x, 0 ≤ G n i x := fun n i x => mul_nonneg (w.nonneg i x) (b₂ _ _ (r0 n))
  let V : ℝ := ∑ i, ∫ x, w.wgt i x*C₂
  have VG : ∀ n i, ∫ x, G n i x ≤ V := fun n i => by
    refine (Finset.single_le_sum (f := fun i => ∫ x, G n i x) (fun i _ => integral_nonneg (pG n i)) (Finset.mem_univ i)).trans_eq ?_
    have : ∀ i, ∫ x, G n i x = (∫ x, w.wgt i x*(S.grad ((n:ℝ)+1)⁻¹).div (c i x))+∫ x, w.wgt i x*C₂ := fun i => by
      rw [Ge]; exact integral_add (cG' _ i) (cW i)
    simp_rw [this]
    rw [Finset.sum_add_distrib,w.div_zero,zero_add]
  let L : w.ι → A.E → ENNReal := fun i x => liminf (fun n => ENNReal.ofReal (G n i x)) atTop
  have mG : ∀ n i, Measurable fun x => ENNReal.ofReal (G n i x) := fun n i => by
    have : Continuous (G n i) := by rw [Ge]; exact (w.div_cont _ i).add ((w.cont i).mul continuous_const)
    exact ENNReal.measurable_ofReal.comp this.measurable
  have mL : ∀ i, Measurable (L i) := fun i => Measurable.liminf fun n => mG n i
  have fL : ∀ i, ∫⁻ x, L i x ≠ ⊤ := fun i => by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal V) ENNReal.ofReal_ne_top (le_trans (lintegral_liminf_le fun n => mG n i) ?_)
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n,hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (cG n i) (.of_forall (pG n i))]
    exact ENNReal.ofReal_le_ofReal (VG n i)
  have hL : ∀ i x, ENNReal.ofReal (w.wgt i x*h (c i x)) ≤ L i x := fun i x => by
    refine le_liminf_of_le (by isBoundedDefault) ((up.eventually (b₃ (c i x))).mono fun n hn => ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn (w.nonneg i x))
  have dom : ∀ i, ∀ᵐ x : A.E, w.wgt i x*h (c i x) ≤ (L i x).toReal := fun i => by
    filter_upwards [ae_lt_top (mL i) (fL i)] with x hx
    have := ENNReal.toReal_mono hx.ne (hL i x)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (w.nonneg i x) (h0 _))] at this
  have iL : ∀ i, Integrable fun x => C₁*(L i x).toReal := fun i => (integrable_toReal_of_lintegral_ne_top (mL i).aemeasurable (fL i)).const_mul _
  have mF : ∀ n i, AEStronglyMeasurable (F n i) := fun n i => (w.div_cont _ i).aestronglyMeasurable
  have bF : ∀ n i, ∀ᵐ x : A.E, ‖F n i x‖ ≤ C₁*(L i x).toReal := fun n i => (dom i).mono fun x hx => by
    change |w.wgt i x*_| ≤ _
    rw [abs_mul,abs_of_nonneg (w.nonneg i x)]
    calc _ ≤ w.wgt i x*(C₁*h (c i x)) := mul_le_mul_of_nonneg_left (b₁ _ _ (r0 n)) (w.nonneg i x)
      _ = C₁*(w.wgt i x*h (c i x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx C0₁
  have lF : ∀ i x, Tendsto (fun n => F n i x) atTop (𝓝 (w.wgt i x*t (c i x))) := fun i x => by
    refine tendsto_const_nhds.congr' ((up.eventually (b₄ (c i x))).mono fun n hn => ?_)
    change _ = w.wgt i x*_; rw [hn]
  have lim := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_integral_of_dominated_convergence _ (fun n => mF n i) (iL i) (fun n => bF n i) (.of_forall (lF i))
  have zero : ∑ i, ∫ x, w.wgt i x*t (c i x) = 0 := by
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => ?_)
    exact (w.div_zero _).symm
  have pt : ∀ i x, 0 ≤ w.wgt i x*t (c i x) := fun i x => mul_nonneg (w.nonneg i x) (t0 _)
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg (pt i)).mp zero i (Finset.mem_univ i)
  have it : Integrable fun x => w.wgt i x*t (c i x) := by
    refine (iL i).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => mF n i) (.of_forall (lF i))) ?_
    filter_upwards [ae_all_iff.mpr fun n => bF n i] with x hx
    exact le_of_tendsto (lF i x).norm (.of_forall hx)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (pt i) it).mp each] with x hx nx
  exact b₅ _ ((mul_eq_zero.mp hx).resolve_left nx)

variable {S}

/-- The property does not depend on the chart. -/
theorem good_change {p q : X} {g : Γ} {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r p)) (e : A.c p z = g • q) (h : S.Good q 0) : S.Good p z := by
  intro D hD l
  have h0 : (0 : A.E) ∈ ball 0 (A.r q) := mem_ball_self (A.pos q)
  obtain ⟨φ,U,oU,yU,sU,φy,sφ,mφ,eq,law⟩ := A.change p q g⁻¹ z hz 0 h0 (by rw [A.centre,e,inv_smul_smul])
  have hφ : ContDiffAt ℂ ∞ φ 0 := sφ.contDiffAt (oU.mem_nhds yU)
  have m := S.move (D := D) h0 (Filter.mem_of_superset (oU.mem_nhds yU) fun w hw => sφ.contDiffAt (oU.mem_nhds hw)) (by rw [φy]; exact hz)
    (Filter.mem_of_superset (oU.mem_nhds yU) eq) (by rw [φy]; exact hD)
  have z' := h _ m l
  change levi (D.Q l ∘ φ) 0 = 0 at z'
  have onto : ∀ v, ∃ u, fderiv ℝ φ 0 u = v := fun v => by
    have inj : Function.Injective (A.a p z).toLinearMap := (injective_iff_map_eq_zero _).mpr fun u hu => by
      by_contra n
      have := A.posdef p z hz u n
      change A.a p z u = 0 at hu
      rw [hu,inner_zero_left] at this
      exact lt_irrefl _ this
    obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj v
    have l₀ := law 0 yU
    rw [φy] at l₀
    refine ⟨A.a q 0 (ContinuousLinearMap.adjoint (fderiv ℂ φ 0) u),?_⟩
    rw [(fderiv_holo (hφ.of_le two_inf)).self_of_nhds,← hu]
    change _ = A.a p z u
    rw [l₀]; rfl
  ext v x
  obtain ⟨v,rfl⟩ := onto v
  obtain ⟨x,rfl⟩ := onto x
  have := levi_pull (Q := D.Q l) hφ (by rw [φy]; exact S.smooth hD l) v x
  rw [z',φy] at this
  exact this.symm

theorem good_dense {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {U : Set A.E} (hU : U ∈ 𝓝 y) :
    ∃ z ∈ U, z ∈ ball (0 : A.E) (A.r p) ∧ S.Good p z := by
  let _ : MeasurableSpace A.E := borel A.E
  have : BorelSpace A.E := ⟨rfl⟩
  obtain ⟨w⟩ := exists_weights A
  obtain ⟨g,i,x₀,hx₀,e⟩ := w.cover (A.c p y)
  obtain ⟨φ,O,oO,yO,sO,φy,sφ,mφ,eq,-⟩ := A.change p (w.q i) g⁻¹ y hy _ (w.mem i x₀ hx₀.ne') (by rw [← e,inv_smul_smul])
  have cs : Continuous fun x : A.E => w.δ i • x := continuous_const_smul _
  have n : ∀ᶠ x in 𝓝 x₀, w.δ i • x ∈ O ∧ φ (w.δ i • x) ∈ U ∧ 0 < w.wgt i x := by
    have c : ContinuousAt (fun x : A.E => φ (w.δ i • x)) x₀ := ((sφ.contDiffAt (oO.mem_nhds yO)).continuousAt).comp cs.continuousAt
    exact (cs.continuousAt.eventually (oO.mem_nhds yO)).and ((c.eventually (by beta_reduce; rw [φy]; exact hU)).and ((w.cont i).continuousAt.eventually (lt_mem_nhds hx₀)))
  have fr := (S.ae_good w i)
  obtain ⟨V,hV,oV,xV⟩ := _root_.eventually_nhds_iff.mp n
  have pos : 0 < volume V := oV.measure_pos _ ⟨x₀,xV⟩
  obtain ⟨x,hx,gx⟩ : ∃ x ∈ V, w.wgt i x ≠ 0 → S.Good (A.c (w.q i) (w.δ i • x)) 0 := by
    by_contra no
    push Not at no
    exact pos.ne' (measure_mono_null (fun x hx => fun h => (no x hx).2 (h (no x hx).1)) fr)
  obtain ⟨h₁,h₂,h₃⟩ := hV x hx
  exact ⟨_,h₂,mφ h₁,good_change (g := g) (mφ h₁) (by rw [eq _ h₁,smul_inv_smul]) (gx h₃.ne')⟩

/-- The sheets are pluriharmonic, also at the singular points. -/
theorem pluri {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (hD : S.At p y D) (l : Fin D.k) :
    ∀ᶠ z in 𝓝 y, levi (D.Q l) z = 0 := by
  have cont : ∀ᶠ z in 𝓝 y, ∀ v w, ContinuousAt (fun x => levi (D.Q l) x v w) z := by
    filter_upwards [((S.smooth hD l).of_le two_inf).eventually two_finite] with z hz v w
    have a : ContinuousAt (hess (D.Q l)) z := ((hz.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((a.clm_apply continuousAt_const).clm_apply continuousAt_const).add ((a.clm_apply continuousAt_const).clm_apply continuousAt_const)
  filter_upwards [cont,(S.refine hy hD 1 one_pos).eventually_nhds,isOpen_ball.mem_nhds hy] with z cz hz mz
  ext v w
  by_contra n
  have o : ∀ᶠ x in 𝓝 z, levi (D.Q l) x v w ≠ 0 := (cz v w).eventually (isOpen_ne.mem_nhds n)
  obtain ⟨x,hx,mx,gx⟩ := S.good_dense mz (hz.and o)
  obtain ⟨D',hD'⟩ := S.ex p x mx
  obtain ⟨g,-,h₂,-⟩ := hx.1 D' hD'
  refine hx.2 ?_
  rw [levi_sum (S.smooth hD') h₂,Finset.sum_eq_zero fun l' _ => gx D' hD' l']; rfl
end SheetMap
end HarmonicMaps
