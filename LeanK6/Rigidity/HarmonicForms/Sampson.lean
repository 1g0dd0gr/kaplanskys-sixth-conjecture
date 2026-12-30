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

public import LeanK6.Rigidity.HarmonicForms.Pluri

@[expose] public section

set_option autoImplicit false

/-! §4.1. Harmonic metrics on a Kähler manifold with a proper cocompact
action are pluriharmonic. The divergence of an invariant one-form is a sum
of squares involving the component of type (1,1) of the covariant derivative
and the commutators. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Derivative
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (W) in
/-- Multiplication by the imaginary unit as a continuous map. -/
def turnL : W →L[ℝ] W := LinearMap.toContinuousLinearMap (turn W)

theorem turnL_apply (v : W) : turnL W v = turn W v := rfl

variable {F : W → W →L[ℝ] V} {U : Set W}

theorem lev_add_left (x v v' w : W) : lev F x (v+v') w = lev F x v w+lev F x v' w := by
  simp only [lev,map_add,add_apply]; abel
theorem lev_add_right (x v w w' : W) : lev F x v (w+w') = lev F x v w+lev F x v w' := by
  simp only [lev,map_add,add_apply]; abel
theorem lev_smul_left (r : ℝ) (x v w : W) : lev F x (r • v) w = r • lev F x v w := by
  simp only [lev,map_smul,smul_apply,smul_add]
theorem lev_smul_right (r : ℝ) (x v w : W) : lev F x v (r • w) = r • lev F x v w := by
  simp only [lev,map_smul,smul_apply,smul_add]

/-- The symmetric part of `lev`. -/
def tee (F : W → W →L[ℝ] V) (x v w : W) : V := (1/4 : ℝ) • (lev F x v w+lev F x w v)

/-- The derivative of `lev` along a map which is constant to first order. -/
theorem lev_has (oU : IsOpen U) (sF : ContDiffOn ℝ ∞ F U) {x : W} (hx : x ∈ U) {r s : W → W}
    (hr : HasFDerivAt r (0 : W →L[ℝ] W) x) (hs : HasFDerivAt s (0 : W →L[ℝ] W) x) :
    ∃ L : W →L[ℝ] V, HasFDerivAt (fun y => lev F y (r y) (s y)) L x ∧
      ∀ m, L m = hess F x m (r x) (s x)+hess F x m (turn W (s x)) (turn W (r x)) := by
  have dd : HasFDerivAt (fderiv ℝ F) (hess F x) x := hess_deriv (at_two oU sF hx)
  have t : ∀ {r : W → W}, HasFDerivAt r (0 : W →L[ℝ] W) x →
      HasFDerivAt (fun y => turnL W (r y)) (0 : W →L[ℝ] W) x := fun h =>
    ((turnL W).hasFDerivAt.comp x h).congr_fderiv (ContinuousLinearMap.comp_zero _)
  refine ⟨_,((dd.clm_apply hr).clm_apply hs).add ((dd.clm_apply (t hs)).clm_apply (t hr)),
    fun m => ?_⟩
  simp [turnL_apply]

theorem lev_smooth (oU : IsOpen U) (sF : ContDiffOn ℝ ∞ F U) {r s : W → W}
    (hr : ContDiffOn ℝ ∞ r U) (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (fun y => lev F y (r y) (s y)) U := by
  have dF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := sF.fderiv_of_isOpen oU (by simp)
  have t : ∀ {r : W → W}, ContDiffOn ℝ ∞ r U → ContDiffOn ℝ ∞ (fun y => turnL W (r y)) U :=
    fun h => (turnL W).contDiff.comp_contDiffOn h
  exact ((dF.clm_apply hr).clm_apply hs).add ((dF.clm_apply (t hs)).clm_apply (t hr))
end Derivative

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

open Form

/-- The inverse metric is constant to first order at the centre of a chart. -/
theorem flat_vec (K : ClosedHermitianForm Γ X) (p : X) (v : K.E) :
    HasFDerivAt (fun x => re (K.a p x) v) (0 : K.E →L[ℝ] K.E) 0 := by
  have d := (((K.smooth p).contDiffAt (isOpen_ball.mem_nhds (centre_mem p))).differentiableAt
    (by simp)).hasFDerivAt
  rw [K.flat] at d
  exact ((ContinuousLinearMap.apply ℝ K.E v).hasFDerivAt.comp 0
    ((ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).hasFDerivAt.comp 0 d)).congr_fderiv
      (by rw [ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero])

theorem vec_smooth (K : ClosedHermitianForm Γ X) (p : X) (v : K.E) :
    ContDiffOn ℝ ∞ (fun x => re (K.a p x) v) (ball 0 (K.r p)) :=
  (ContinuousLinearMap.apply ℝ K.E v).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.restrictScalarsL ℂ K.E K.E ℝ ℝ).contDiff.comp_contDiffOn (K.smooth p))

/-- The law of the inverse metric for every change of charts. -/
theorem metric_law (K : ClosedHermitianForm Γ X) {p q : X} {g : Γ} {y : K.E} (hy : y ∈ ball (0 : K.E) (K.r q))
    {φ : K.E → K.E} (hφ : ContDiffAt ℂ ∞ φ y) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) :
    K.a p (φ y) = (fderiv ℂ φ y).comp ((K.a q y).comp
      (ContinuousLinearMap.adjoint (fderiv ℂ φ y))) := by
  obtain ⟨β,U,oU,xU,_,be,db,_,eb,_⟩ :=
    K.change q p g⁻¹ y hy _ hp (by rw [e.self_of_nhds,inv_smul_smul])
  have t : Tendsto β (𝓝 (φ y)) (𝓝 y) := by
    have k := (db.continuousOn.continuousAt (oU.mem_nhds xU)).tendsto
    rwa [be] at k
  have freq : ∃ᶠ z in 𝓝 y, ClearAt (K.c p) (φ z) := by
    apply (K.chart p).real.regular_image hp hφ.continuousAt t
    filter_upwards [oU.mem_nhds xU,t.eventually e] with x h k
    rw [eb x h,k,inv_smul_smul]
  have d := hφ.continuousAt_fderiv (by simp)
  have a := (K.smooth p).continuousOn.continuousAt (isOpen_ball.mem_nhds hp)
  have b := (K.smooth q).continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
  refine close_eq (a.comp hφ.continuousAt)
    (d.clm_comp (b.clm_comp (ContinuousLinearMap.adjoint.continuous.continuousAt.comp d))) ?_
  have ne : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ 1 φ z :=
    (show ContDiffAt ℂ 1 φ y from hφ.of_le (by norm_num)).eventually (by simp)
  apply (freq.and_eventually (e.eventually_nhds.and (ne.and
    ((hφ.continuousAt.eventually (isOpen_ball.mem_nhds hp)).and (isOpen_ball.mem_nhds hy))))).mono
  rintro z ⟨k,hz,dz,az,bz⟩
  obtain ⟨ψ,N,oN,zN,_,ψz,sψ,_,eq,law⟩ := K.change p q g _ az z bz hz.self_of_nhds
  have same : φ =ᶠ[𝓝 z] ψ := by
    refine k.germ dz.continuousAt (sψ.continuousOn.continuousAt (oN.mem_nhds zN)) ψz ?_
    filter_upwards [oN.mem_nhds zN,hz] with v m n
    exact MulAction.injective g (n.symm.trans (eq v m))
  have u := law z zN
  rw [ψz,← same.fderiv_eq] at u
  exact u

variable (F : K.Field (conj P))

/-- The bilinear map defining the one-form in the divergence identity. -/
def Field.pairing (p : X) (x η : K.E) : K.E →ₗ[ℝ] K.E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => trL E (tee (F.val p) x v η*F.val p x w))
    (fun v v' w => by
      rw [tee,tee,tee,lev_add_left,lev_add_right,← map_add,← add_mul]; congr 2; module)
    (fun r v w => by
      rw [tee,tee,lev_smul_left,lev_smul_right,← map_smul,← smul_mul_assoc]; congr 2; module)
    (fun v w w' => by rw [map_add,mul_add,map_add])
    (fun r v w => by rw [map_smul,mul_smul_comm,map_smul])

/-- The one-form in the divergence identity. -/
def Field.ss (p : X) (x : K.E) : K.E →ₗ[ℝ] ℝ where
  toFun η := ∑ k, trL E (tee (F.val p) x (re (K.a p x) (bas K.E k)) η*F.val p x (bas K.E k))
  map_add' η η' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tee,tee,tee,lev_add_left,lev_add_right,← map_add,← add_mul]; congr 2; module
  map_smul' r η := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tee,tee,lev_smul_left,lev_smul_right,RingHom.id_apply,← map_smul,← smul_mul_assoc]
    congr 2; module

theorem Field.ss_smooth (p : X) (v : K.E) :
    ContDiffOn ℝ ∞ (fun x => F.ss p x v) (ball 0 (K.r p)) := by
  have h : ∀ k, ContDiffOn ℝ ∞ (fun x => trL E (tee (F.val p) x (re (K.a p x) (bas K.E k)) v*
      F.val p x (bas K.E k))) (ball 0 (K.r p)) := fun k => by
    have t : ContDiffOn ℝ ∞ (fun x => tee (F.val p) x (re (K.a p x) (bas K.E k)) v)
        (ball 0 (K.r p)) :=
      ((lev_smooth isOpen_ball (F.smooth p) (K.vec_smooth p _) contDiffOn_const).add
        (lev_smooth isOpen_ball (F.smooth p) contDiffOn_const (K.vec_smooth p _))).const_smul
          (1/4 : ℝ)
    exact (trL E).contDiff.comp_contDiffOn (t.mul ((F.smooth p).clm_apply contDiffOn_const))
  change ContDiffOn ℝ ∞ (fun x => ∑ k, trL E (tee (F.val p) x (re (K.a p x) (bas K.E k)) v*
    F.val p x (bas K.E k))) (ball 0 (K.r p))
  exact ContDiffOn.sum fun k _ => h k

theorem Field.ss_law (p q : X) (g : Γ) (y : K.E) (hy : y ∈ ball (0 : K.E) (K.r q))
    (φ : K.E → K.E) (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) (w : K.E) :
    F.ss q y w = F.ss p (φ y) (fderiv ℝ φ y w) := by
  have l := K.metric_law hy hφ.self_of_nhds hp e
  refine trace_law (b := F.pairing q y w) (b' := F.pairing p (φ y) (fderiv ℝ φ y w))
    (K.symm q y hy) (K.semidef q hy) hφ.self_of_nhds l fun v u => ?_
  change trL E (tee (F.val q) y v w*F.val q y u) = trL E (tee (F.val p) (φ y) (fderiv ℝ φ y v)
    (fderiv ℝ φ y w)*F.val p (φ y) (fderiv ℝ φ y u))
  rw [tee,tee,F.lev_law hy hφ hp e,F.lev_law hy hφ hp e,F.law p q g y hy φ hφ hp e,← map_add,
    ← map_smul,← conj_mul,trace_conj]

/-- The invariant one-form used to integrate the divergence identity. -/
def Field.form : K.OneForm := OneForm.of F.ss F.ss_smooth fun p q g y hy φ hφ hp e w =>
  F.ss_law p q g y hy φ hφ hp e w

variable (curl : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
  fderiv ℝ (F.val p) x v w-fderiv ℝ (F.val p) x w v = F.val p x w*F.val p x v-F.val p x v*F.val p x w)

/-- The derivatives of the connection at the centre of a chart. -/
def Field.jet (p : X) : Jet K.E (E →L[ℝ] E) := jetOf (F.val p) isOpen_ball (F.smooth p) (curl p)
  (centre_mem p)

theorem Field.jet_T (p : X) (v w : K.E) : (F.jet curl p).T v w = tee (F.val p) 0 v w := by
  change (1/2 : ℝ) • ((1/2 : ℝ) • (fderiv ℝ (F.val p) 0 v w+fderiv ℝ (F.val p) 0 w v)+
    (1/2 : ℝ) • (fderiv ℝ (F.val p) 0 (turn K.E v) (turn K.E w)+
      fderiv ℝ (F.val p) 0 (turn K.E w) (turn K.E v))) = _
  rw [tee,lev,lev]; module

/-- The divergence of the one-form in terms of the derivatives at the centre. -/
theorem Field.form_div (p : X) : F.form.div p = ∑ k, ∑ l,
    (trL E ((F.jet curl p).M (bas K.E l) (bas K.E k) (bas K.E l)*(F.jet curl p).P (bas K.E k))+
      trL E ((F.jet curl p).T (bas K.E k) (bas K.E l)*(F.jet curl p).D (bas K.E l) (bas K.E k))) := by
  have dF : HasFDerivAt (F.val p) (fderiv ℝ (F.val p) 0) 0 := (F.diff p (centre_mem p)).hasFDerivAt
  have each : ∀ l k, ∃ L : K.E →L[ℝ] ℝ, HasFDerivAt (fun x => trL E (tee (F.val p) x
      (re (K.a p x) (bas K.E k)) (bas K.E l)*F.val p x (bas K.E k))) L 0 ∧
      ∀ m, L m = trL E ((F.jet curl p).M m (bas K.E k) (bas K.E l)*(F.jet curl p).P (bas K.E k))+
        trL E ((F.jet curl p).T (bas K.E k) (bas K.E l)*(F.jet curl p).D m (bas K.E k)) := by
    intro l k
    have h0 := centre_mem (K := K) p
    obtain ⟨L₁,d₁,e₁⟩ := lev_has isOpen_ball (F.smooth p) h0 (K.flat_vec p (bas K.E k))
      (hasFDerivAt_const (bas K.E l) (0 : K.E))
    obtain ⟨L₂,d₂,e₂⟩ := lev_has isOpen_ball (F.smooth p) h0
      (hasFDerivAt_const (bas K.E l) (0 : K.E)) (K.flat_vec p (bas K.E k))
    have d₃ : HasFDerivAt (fun x => F.val p x (bas K.E k))
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (bas K.E k)).comp (fderiv ℝ (F.val p) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (bas K.E k)).hasFDerivAt.comp (0 : K.E) dF
    have d₄ := (trL E).hasFDerivAt.comp (0 : K.E) (((d₁.add d₂).const_smul (1/4 : ℝ)).mul' d₃)
    refine ⟨_,d₄,fun m => ?_⟩
    have a0 : re (K.a p 0) (bas K.E k) = bas K.E k := by rw [K.one]; rfl
    rw [F.jet_T curl]
    change trL E (((1/4 : ℝ) • (lev (F.val p) 0 (re (K.a p 0) (bas K.E k)) (bas K.E l)+
      lev (F.val p) 0 (bas K.E l) (re (K.a p 0) (bas K.E k))))*fderiv ℝ (F.val p) 0 m (bas K.E k)+
        ((1/4 : ℝ) • (L₁ m+L₂ m))*F.val p 0 (bas K.E k)) = _
    rw [e₁,e₂,a0,map_add,add_comm]
    congr 3
    change _ = (1/2 : ℝ) • ((1/2 : ℝ) • (hess (F.val p) 0 m (bas K.E k) (bas K.E l)+
      hess (F.val p) 0 m (bas K.E l) (bas K.E k))+(1/2 : ℝ) •
        (hess (F.val p) 0 m (turn K.E (bas K.E k)) (turn K.E (bas K.E l))+
          hess (F.val p) 0 m (turn K.E (bas K.E l)) (turn K.E (bas K.E k))))
    module
  choose L dL eL using each
  have s : ∀ l, HasFDerivAt (fun x => F.ss p x (bas K.E l)) (∑ k, L l k) 0 := fun l => by
    change HasFDerivAt (fun x => ∑ k, trL E (tee (F.val p) x (re (K.a p x) (bas K.E k))
      (bas K.E l)*F.val p x (bas K.E k))) (∑ k, L l k) 0
    exact HasFDerivAt.fun_sum fun k _ => dL l k
  refine (OneForm.of_div s).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ => eL l k _

/-- The curl of the logarithmic derivative of a metric. -/
theorem Metric.torsion (M : K.Metric P) (p : X) (x : K.E) (hx : x ∈ ball (0 : K.E) (K.r p))
    (v w : K.E) : fderiv ℝ (M.conn.val p) x v w-fderiv ℝ (M.conn.val p) x w v =
      M.conn.val p x w*M.conn.val p x v-M.conn.val p x v*M.conn.val p x w :=
  logd_curl isOpen_ball (M.smooth p) (fun _ _ => M.pos _) hx v w

theorem Metric.jet_B (M : K.Metric P) (p : X) (v w : K.E) :
    SA (M.chart p 0) ((M.conn.jet M.torsion p).B v w) := by
  have e : (M.conn.jet M.torsion p).B v w =
      (1/2 : ℝ) • (op (inv (M.chart p 0))*op (hess (M.chart p) 0 v w+hess (M.chart p) 0 w v)+
        (-1 : ℝ) • (M.conn.val p 0 v*M.conn.val p 0 w+M.conn.val p 0 w*M.conn.val p 0 v)) := by
    have d : ∀ v w, fderiv ℝ (logd (M.chart p)) 0 v w = _ := fun v w =>
      logd_deriv (h := M.chart p) isOpen_ball (M.smooth p) (fun x _ => M.pos _) (centre_mem p) v w
    change (1/2 : ℝ) • (fderiv ℝ (logd (M.chart p)) 0 v w+fderiv ℝ (logd (M.chart p)) 0 w v) = _
    rw [d,d,map_add,mul_add]
    change _ = (1/2 : ℝ) • (_+(-1 : ℝ) • (logd (M.chart p) 0 v*logd (M.chart p) 0 w+
      logd (M.chart p) 0 w*logd (M.chart p) 0 v))
    rw [logd_apply,logd_apply]
    module
  rw [e]
  exact ((sa_of (M.pos _) _).add (((M.sa p 0 v).anti (M.sa p 0 w)).smul _)).smul _

/-- Every harmonic metric is pluriharmonic. -/
theorem Metric.pluri (M : K.Metric P) (hM : M.Flat) (p : X) (v w : K.E) :
    lev (M.conn.val p) 0 v w = 0 := by
  have hT : ∀ p v w, SA (M.chart p 0) ((M.conn.jet M.torsion p).T v w) := fun p v w => by
    rw [Jet.T_apply]
    exact ((M.jet_B p v w).add (M.jet_B p _ _)).smul _
  have hC : ∀ p v w, SK (M.chart p 0) ((M.conn.jet M.torsion p).C' v w) := fun p v w => by
    rw [Jet.C'_apply]
    exact (((M.sa p 0 v).comm (M.sa p 0 w)).sub ((M.sa p 0 _).comm (M.sa p 0 _))).smul _
  have id : ∀ p, M.conn.form.div p = ∑ k, ∑ l, trL E ((M.conn.jet M.torsion p).T (bas K.E k)
      (bas K.E l)*(M.conn.jet M.torsion p).T (bas K.E k) (bas K.E l))-(1/4 : ℝ)*∑ k, ∑ l,
        trL E ((M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)*
          (M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)) := fun p => by
    rw [M.conn.form_div M.torsion]
    exact (M.conn.jet M.torsion p).siu (hM p) (M.conn.flat_deriv conj_one hM p) (trL E).toLinearMap
      (trL_comm (W := E))
  have t0 : ∀ p, 0 ≤ ∑ k, ∑ l, trL E ((M.conn.jet M.torsion p).T (bas K.E k) (bas K.E l)*
      (M.conn.jet M.torsion p).T (bas K.E k) (bas K.E l)) := fun p =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ((hT p _ _).square (M.pos _)).1
  have c0 : ∀ p, ∑ k, ∑ l, trL E ((M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)*
      (M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)) ≤ 0 := fun p =>
    Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun l _ => ((hC p _ _).square (M.pos _)).1
  have z := M.conn.form.vanish (fun p => by rw [id]; linarith [t0 p,c0 p]) p
  rw [id] at z
  have zT : ∑ k, ∑ l, trL E ((M.conn.jet M.torsion p).T (bas K.E k) (bas K.E l)*
      (M.conn.jet M.torsion p).T (bas K.E k) (bas K.E l)) = 0 := by linarith [t0 p,c0 p]
  have zC : ∑ k, ∑ l, trL E ((M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)*
      (M.conn.jet M.torsion p).C' (bas K.E k) (bas K.E l)) = 0 := by linarith [t0 p,c0 p]
  have eT : (M.conn.jet M.torsion p).T = 0 := by
    refine (bas K.E).toBasis.ext fun k => (bas K.E).toBasis.ext fun l => ?_
    rw [OrthonormalBasis.coe_toBasis]
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      ((hT p _ _).square (M.pos _)).1).mp zT k (Finset.mem_univ k)
    exact ((hT p _ _).square (M.pos _)).2 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      ((hT p _ _).square (M.pos _)).1).mp h₁ l (Finset.mem_univ l))
  have eC : (M.conn.jet M.torsion p).C' = 0 := by
    refine (bas K.E).toBasis.ext fun k => (bas K.E).toBasis.ext fun l => ?_
    rw [OrthonormalBasis.coe_toBasis]
    have h₁ := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => Finset.sum_nonpos fun l _ =>
      ((hC p _ _).square (M.pos _)).1).mp zC k (Finset.mem_univ k)
    exact ((hC p _ _).square (M.pos _)).2 ((Finset.sum_eq_zero_iff_of_nonpos fun l _ =>
      ((hC p _ _).square (M.pos _)).1).mp h₁ l (Finset.mem_univ l))
  have a := congrArg (fun T : K.E →ₗ[ℝ] K.E →ₗ[ℝ] (E →L[ℝ] E) => T v w) eT
  have b := congrArg (fun T : K.E →ₗ[ℝ] K.E →ₗ[ℝ] (E →L[ℝ] E) => T v w) eC
  beta_reduce at a b
  rw [Jet.T_apply] at a
  rw [Jet.C'_apply] at b
  have d₁ := (M.conn.jet M.torsion p).D_eq v w
  have d₂ := (M.conn.jet M.torsion p).D_eq (turn K.E w) (turn K.E v)
  have s₁ := (M.conn.jet M.torsion p).B_symm (turn K.E w) (turn K.E v)
  have s₂ := (M.conn.jet M.torsion p).C_symm (turn K.E w) (turn K.E v)
  change (M.conn.jet M.torsion p).D v w+(M.conn.jet M.torsion p).D (turn K.E w) (turn K.E v) = 0
  rw [d₁,d₂,s₁,s₂]
  have a' := (smul_eq_zero.mp a).resolve_left (by norm_num)
  have b' := (smul_eq_zero.mp b).resolve_left (by norm_num)
  rw [smul_neg,sub_neg_eq_add]
  calc _ = ((M.conn.jet M.torsion p).B v w+(M.conn.jet M.torsion p).B (turn K.E v) (turn K.E w))-
      (1/2 : ℝ) • ((M.conn.jet M.torsion p).C v w-(M.conn.jet M.torsion p).C (turn K.E v) (turn K.E w)) :=
        by module
    _ = 0 := by rw [a',b',smul_zero,sub_zero]
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
