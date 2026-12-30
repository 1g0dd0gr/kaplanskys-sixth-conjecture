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

public import LeanK6.Rigidity.HarmonicForms.Affine

@[expose] public section

set_option autoImplicit false

/-! §4.1. Solutions of the harmonic equation with an affine action are
pluriharmonic: the part of type (1,1) of the covariant derivative of their
differential vanishes. This property is stable under holomorphic
pullback. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Change
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The part of type (1,1) of the covariant derivative of a one-form. -/
def hop (b : W → W →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (x v w : W) : E :=
  (1/2 : ℝ) • (fderiv ℝ b x v w+Q x w (b x v)+
    (fderiv ℝ b x (turn W v) (turn W w)+Q x (turn W v) (b x (turn W w))))

/-- The part of type (1,1) under a holomorphic map. -/
theorem hop_change {b : W' → W' →L[ℝ] E} {Q : W' → W' →L[ℝ] (E →L[ℝ] E)} {b' : W → W →L[ℝ] E'}
    {Q' : W → W →L[ℝ] (E' →L[ℝ] E')} {φ : W → W'} {y : W} {κ : E →L[ℝ] E'}
    (hφ : ContDiffAt ℂ ∞ φ y) (hb : DifferentiableAt ℝ b (φ y))
    (e : ∀ᶠ z in 𝓝 y, ∀ w, b' z w = κ (b (φ z) (fderiv ℝ φ z w)))
    (eQ : ∀ w u, Q' y w (κ u) = κ (Q (φ y) (fderiv ℝ φ y w) u)) (v w : W) :
    hop b' Q' y v w = κ (hop b Q (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
  have h := hess_turn (hφ.of_le (by norm_num)) v w
  have e0 := e.self_of_nhds
  rw [hop,hop,deriv_change hφ hb e,deriv_change hφ hb e,e0,e0,eQ,eQ,fderiv_turn hφ,fderiv_turn hφ,
    turn_apply v,turn_apply w,h,map_neg]
  simp only [map_add,map_neg,map_smul]
  module

variable {b : W → W →L[ℝ] E} {Q : W → W →L[ℝ] (E →L[ℝ] E)}

theorem hop_add_left (x v v' w : W) : hop b Q x (v+v') w = hop b Q x v w+hop b Q x v' w := by
  simp only [hop,map_add,add_apply]; module
theorem hop_add_right (x v w w' : W) : hop b Q x v (w+w') = hop b Q x v w+hop b Q x v w' := by
  simp only [hop,map_add,add_apply]; module
theorem hop_smul_left (r : ℝ) (x v w : W) : hop b Q x (r • v) w = r • hop b Q x v w := by
  simp only [hop,map_smul,smul_apply]; module
theorem hop_smul_right (r : ℝ) (x v w : W) : hop b Q x v (r • w) = r • hop b Q x v w := by
  simp only [hop,map_smul,smul_apply]; module

/-- `hop` as a bilinear map. -/
def hopL (b : W → W →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (x : W) : W →ₗ[ℝ] W →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (hop b Q x) (fun v v' w => hop_add_left x v v' w)
    (fun r v w => hop_smul_left r x v w) (fun v w w' => hop_add_right x v w w')
    fun r v w => hop_smul_right r x v w

/-- The covariant derivative as a bilinear map. -/
def covL (b : W → W →L[ℝ] E) (Q : W → W →L[ℝ] (E →L[ℝ] E)) (x : W) : W →ₗ[ℝ] W →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (fun v w => fderiv ℝ b x v w+Q x w (b x v))
    (fun v v' w => by simp only [map_add,add_apply]; abel)
    (fun r v w => by simp only [map_smul,smul_apply,smul_add])
    (fun v w w' => by simp only [map_add,add_apply]; abel)
    fun r v w => by simp only [map_smul,smul_apply,smul_add]

/-- The trace of the part of type (1,1). -/
theorem hop_trace {κ : Type*} [Fintype κ] {a : W →L[ℂ] W} {ξ : κ → W} (f : Frame (re a) ξ) (x : W) :
    ∑ k, hop b Q x (ξ k) (ξ k) = ∑ k, (fderiv ℝ b x (re a (bas W k)) (bas W k)+
      Q x (bas W k) (b x (re a (bas W k)))) := by
  have h₁ := f.sum (covL b Q x)
  have h₂ := f.turn.sum (covL b Q x)
  change _ = ∑ k, covL b Q x (re a (bas W k)) (bas W k)
  have e : ∀ k, hop b Q x (ξ k) (ξ k) = (1/2 : ℝ) • (covL b Q x (ξ k) (ξ k)+
      covL b Q x (Complex.I • ξ k) (Complex.I • ξ k)) := fun k => rfl
  rw [Finset.sum_congr rfl fun k _ => e k,← Finset.smul_sum,Finset.sum_add_distrib,h₁,h₂]
  module

variable {U : Set W}

/-- The derivative of `hop` along a map which is constant to first order. -/
theorem hop_has (oU : IsOpen U) (sb : ContDiffOn ℝ ∞ b U) (sQ : ContDiffOn ℝ ∞ Q U) {x : W}
    (hx : x ∈ U) {r : W → W} (hr : HasFDerivAt r (0 : W →L[ℝ] W) x) (w : W) :
    ∃ L : W →L[ℝ] E, HasFDerivAt (fun y => hop b Q y (r y) w) L x ∧ ∀ m, L m =
      (1/2 : ℝ) • (hess b x m (r x) w+(fderiv ℝ Q x m w (b x (r x))+Q x w (fderiv ℝ b x m (r x)))+
        (hess b x m (turn W (r x)) (turn W w)+
          (fderiv ℝ Q x m (turn W (r x)) (b x (turn W w))+
            Q x (turn W (r x)) (fderiv ℝ b x m (turn W w))))) := by
  have dd : HasFDerivAt (fderiv ℝ b) (hess b x) x := hess_deriv (at_two oU sb hx)
  have db : HasFDerivAt b (fderiv ℝ b x) x :=
    ((sb.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dQ : HasFDerivAt Q (fderiv ℝ Q x) x :=
    ((sQ.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have t : HasFDerivAt (fun y => turnL W (r y)) (0 : W →L[ℝ] W) x :=
    ((turnL W).hasFDerivAt.comp x hr).congr_fderiv (ContinuousLinearMap.comp_zero _)
  have c : ∀ w : W, HasFDerivAt (fun _ : W => w) (0 : W →L[ℝ] W) x := fun w => hasFDerivAt_const w x
  refine ⟨_,((((dd.clm_apply hr).clm_apply (c w)).add ((dQ.clm_apply (c w)).clm_apply
    (db.clm_apply hr))).add (((dd.clm_apply t).clm_apply (c (turn W w))).add ((dQ.clm_apply
      t).clm_apply (db.clm_apply (c (turn W w)))))).const_smul (1/2 : ℝ),fun m => ?_⟩
  simp only [smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,turnL_apply,zero_add]
  module

theorem hop_smooth (oU : IsOpen U) (sb : ContDiffOn ℝ ∞ b U) (sQ : ContDiffOn ℝ ∞ Q U) {r : W → W}
    (hr : ContDiffOn ℝ ∞ r U) (w : W) : ContDiffOn ℝ ∞ (fun y => hop b Q y (r y) w) U := by
  have db : ContDiffOn ℝ ∞ (fderiv ℝ b) U := sb.fderiv_of_isOpen oU (by simp)
  have t : ContDiffOn ℝ ∞ (fun y => turnL W (r y)) U := (turnL W).contDiff.comp_contDiffOn hr
  have c : ∀ w : W, ContDiffOn ℝ ∞ (fun _ : W => w) U := fun w => contDiffOn_const
  exact ((((db.clm_apply hr).clm_apply (c w)).add ((sQ.clm_apply (c w)).clm_apply
    (sb.clm_apply hr))).add (((db.clm_apply t).clm_apply (c (turn W w))).add ((sQ.clm_apply
      t).clm_apply (sb.clm_apply (c (turn W w)))))).const_smul (1/2 : ℝ)
end Change

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P) {F : X → E} (hF : K.Affine P.ρ F)

open Form

include hF in
theorem hop_law (p q : X) (g : Γ) (y : K.E) (hy : y ∈ ball (0 : K.E) (K.r q))
    (φ : K.E → K.E) (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : K.E) (K.r p))
    (e : ∀ᶠ z in 𝓝 y, K.c q z = g • K.c p (φ z)) (v w : K.E) :
    hop (K.slope F q) (M.conn.val q) y v w =
      P.ρ g (hop (K.slope F p) (M.conn.val p) (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
  refine hop_change hφ.self_of_nhds (hF.d.diff p hp) (hF.d.near hy hφ hp e) (fun w u => ?_) v w
  rw [M.conn.law p q g y hy φ hφ hp e]
  change P.ρ g (_root_.id (M.conn.val p (φ y) (fderiv ℝ φ y w)) (P.ρ g⁻¹ (P.ρ g u))) = _
  rw [Net.rep_inv (ρ := P.ρ)]; rfl

include hF in
/-- The harmonic operator at every point of a chart, moved by the group. -/
theorem box_move (p : X) (g : Γ) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    M.box F (g • K.c p x) =
      P.ρ g (∑ k, (fderiv ℝ (K.slope F p) x (re (K.a p x) (bas K.E k)) (bas K.E k)+
        M.conn.val p x (bas K.E k) (K.slope F p x (re (K.a p x) (bas K.E k))))) := by
  set q := g • K.c p x with hq
  have h0 : (0 : K.E) ∈ ball 0 (K.r q) := mem_ball_self (K.pos _)
  obtain ⟨φ,N,oN,yN,-,φy,sφ,mφ,eq,law⟩ := K.change p q g x hx 0 h0 (K.centre q)
  have hφ : ContDiffAt ℂ ∞ φ 0 := sφ.contDiffAt (oN.mem_nhds yN)
  have l := law 0 yN
  rw [φy,K.one] at l
  have pu := (frame_one (W := K.E)).push (fderiv ℂ φ 0)
  rw [← l] at pu
  have t₁ := hop_trace (b := K.slope F p) (Q := M.conn.val p) pu x
  have t₂ := hop_trace (b := K.slope F q) (Q := M.conn.val q) (frame_one (W := K.E)) 0
  have d : fderiv ℝ φ 0 = (fderiv ℂ φ 0).restrictScalars ℝ :=
    (fderiv_holo (hφ.of_le (by norm_num))).self_of_nhds
  have e : ∀ k, hop (K.slope F q) (M.conn.val q) 0 (bas K.E k) (bas K.E k) =
      P.ρ g (hop (K.slope F p) (M.conn.val p) x (fderiv ℂ φ 0 (bas K.E k))
        (fderiv ℂ φ 0 (bas K.E k))) :=
    fun k => by
      have := hop_law M hF p q g 0 h0 φ
        (by filter_upwards [oN.mem_nhds yN] with z hz using sφ.contDiffAt (oN.mem_nhds hz))
        (by rw [φy]; exact hx) (by filter_upwards [oN.mem_nhds yN] with z hz using eq z hz)
        (bas K.E k) (bas K.E k)
      rw [φy,d] at this
      exact this
  rw [Finset.sum_congr rfl fun k _ => e k,← map_sum,t₁] at t₂
  exact t₂.symm

include hF in
/-- The harmonic operator at every point of a chart. -/
theorem box_at (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    ∑ k, (fderiv ℝ (K.slope F p) x (re (K.a p x) (bas K.E k)) (bas K.E k)+
      M.conn.val p x (bas K.E k) (K.slope F p x (re (K.a p x) (bas K.E k)))) =
        M.box F (K.c p x) := by
  have h := box_move M hF p 1 hx
  rw [one_smul,map_one] at h
  exact h.symm

include hF in
theorem box_equiv (g : Γ) (p : X) : M.box F (g • p) = P.ρ g (M.box F p) := by
  have h := box_move M hF p g (centre_mem p)
  rw [box_at M hF p (centre_mem p),K.centre] at h
  exact h

include hF in
theorem box_smooth : K.Smooth (M.box F) := fun p => by
  have sF := hF.d.smooth p
  have dF : ContDiffOn ℝ ∞ (fderiv ℝ (K.slope F p)) (ball 0 (K.r p)) :=
    sF.fderiv_of_isOpen isOpen_ball (by simp)
  have h : ContDiffOn ℝ ∞ (fun x => ∑ k, (fderiv ℝ (K.slope F p) x (re (K.a p x) (bas K.E k))
      (bas K.E k)+M.conn.val p x (bas K.E k) (K.slope F p x (re (K.a p x) (bas K.E k)))))
        (ball 0 (K.r p)) := ContDiffOn.sum fun k _ =>
    ((dF.clm_apply (K.vec_smooth p _)).clm_apply contDiffOn_const).add
      (((M.conn.smooth p).clm_apply contDiffOn_const).clm_apply (sF.clm_apply (K.vec_smooth p _)))
  exact h.congr fun x hx => (box_at M hF p hx).symm

variable (h : ∀ p, M.box F p = 0)

include hF h in
/-- The derivative of the harmonic equation at the centre of a chart. -/
theorem box_deriv (p : X) (m : K.E) :
    ∑ k, (hess (K.slope F p) 0 m (bas K.E k) (bas K.E k)+
      (fderiv ℝ (M.conn.val p) 0 m (bas K.E k) (K.slope F p 0 (bas K.E k))+
        M.conn.val p 0 (bas K.E k) (fderiv ℝ (K.slope F p) 0 m (bas K.E k)))) = 0 := by
  have h0 := centre_mem (K := K) p
  have dd : HasFDerivAt (fderiv ℝ (K.slope F p)) (hess (K.slope F p) 0) 0 :=
    hess_deriv (at_two isOpen_ball (hF.d.smooth p) h0)
  have db : HasFDerivAt (K.slope F p) (fderiv ℝ (K.slope F p) 0) 0 := (hF.d.diff p h0).hasFDerivAt
  have dQ : HasFDerivAt (M.conn.val p) (fderiv ℝ (M.conn.val p) 0) 0 :=
    (M.conn.diff p h0).hasFDerivAt
  have a0 : ∀ v : K.E, re (K.a p 0) v = v := fun v => by rw [K.one]; rfl
  have each : ∀ k, ∃ L : K.E →L[ℝ] E, HasFDerivAt (fun x => fderiv ℝ (K.slope F p) x
      (re (K.a p x) (bas K.E k)) (bas K.E k)+M.conn.val p x (bas K.E k)
        (K.slope F p x (re (K.a p x) (bas K.E k)))) L 0 ∧ L m =
      hess (K.slope F p) 0 m (bas K.E k) (bas K.E k)+
      (fderiv ℝ (M.conn.val p) 0 m (bas K.E k) (K.slope F p 0 (bas K.E k))+
        M.conn.val p 0 (bas K.E k) (fderiv ℝ (K.slope F p) 0 m (bas K.E k))) := fun k => by
    have c : HasFDerivAt (fun _ : K.E => bas K.E k) (0 : K.E →L[ℝ] K.E) 0 := hasFDerivAt_const _ _
    have r := K.flat_vec p (bas K.E k)
    refine ⟨_,((dd.clm_apply r).clm_apply c).add ((dQ.clm_apply c).clm_apply (db.clm_apply r)),?_⟩
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,a0,zero_add]
    abel
  choose L dL eL using each
  have s := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => dL k
  have e : (fun x => ∑ k, (fderiv ℝ (K.slope F p) x (re (K.a p x) (bas K.E k)) (bas K.E k)+
      M.conn.val p x (bas K.E k) (K.slope F p x (re (K.a p x) (bas K.E k))))) =ᶠ[𝓝 0]
        fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    rw [box_at M hF p hx,h]
  have u := congrArg (fun T : K.E →L[ℝ] E => T m)
    (s.unique ((hasFDerivAt_const (0 : E) (0 : K.E)).congr_of_eventuallyEq e))
  beta_reduce at u
  rw [sum_apply,Finset.sum_congr rfl fun k _ => eL k] at u
  exact u

/-- The one-form whose divergence is the square of the part of type (1,1). -/
def Metric.hopForm (M : K.Metric P) (p : X) (x : K.E) : K.E →ₗ[ℝ] ℝ where
  toFun η := ∑ k, ⟪op (M.H (K.c p x)) (hop (K.slope F p) (M.conn.val p) x
    (re (K.a p x) (bas K.E k)) η),K.slope F p x (bas K.E k)⟫
  map_add' η η' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hop_add_right,map_add,inner_add_left]
  map_smul' r η := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hop_smul_right,map_smul,real_inner_smul_left]; rfl

/-- The one-form as an invariant one-form. -/
def Metric.hopOne (M : K.Metric P) (hF : K.Affine P.ρ F) : K.OneForm :=
  OneForm.of (M.hopForm (F := F)) (fun p v => by
    have h : ∀ k, ContDiffOn ℝ ∞ (fun x => ⟪op (M.H (K.c p x)) (hop (K.slope F p) (M.conn.val p) x
        (re (K.a p x) (bas K.E k)) v),K.slope F p x (bas K.E k)⟫) (ball 0 (K.r p)) := fun k =>
      ContDiffOn.inner (𝕜 := ℝ) ((op_smooth.comp_contDiffOn (M.smooth p)).clm_apply
        (hop_smooth isOpen_ball (hF.d.smooth p) (M.conn.smooth p) (K.vec_smooth p _) v))
        ((hF.d.smooth p).clm_apply contDiffOn_const)
    change ContDiffOn ℝ ∞ (fun x => ∑ k, ⟪op (M.H (K.c p x)) (hop (K.slope F p) (M.conn.val p) x
      (re (K.a p x) (bas K.E k)) v),K.slope F p x (bas K.E k)⟫) (ball 0 (K.r p))
    exact ContDiffOn.sum fun k _ => h k) (fun p q g y hy φ hφ hp e w => by
    have l := K.metric_law hy hφ.self_of_nhds hp e
    let b : K.E → K.E → X → K.E →ₗ[ℝ] K.E →ₗ[ℝ] ℝ := fun x η p => LinearMap.mk₂ ℝ
      (fun v u => ⟪op (M.H (K.c p x)) (hop (K.slope F p) (M.conn.val p) x v η),K.slope F p x u⟫)
      (fun v v' u => by rw [hop_add_left,map_add,inner_add_left])
      (fun r v u => by rw [hop_smul_left,map_smul,real_inner_smul_left]; rfl)
      (fun v u u' => by rw [map_add,inner_add_right])
      (fun r v u => by rw [map_smul,real_inner_smul_right]; rfl)
    refine trace_law (b := b y w q) (b' := b (φ y) (fderiv ℝ φ y w) p)
      (K.symm q y hy) (K.semidef q hy) hφ.self_of_nhds l fun v u => ?_
    change ⟪op (M.H (K.c q y)) (hop (K.slope F q) (M.conn.val q) y v w),hF.d.val q y u⟫ =
      ⟪op (M.H (K.c p (φ y))) (hop (K.slope F p) (M.conn.val p) (φ y) (fderiv ℝ φ y v)
        (fderiv ℝ φ y w)),hF.d.val p (φ y) (fderiv ℝ φ y u)⟫
    rw [hop_law M hF p q g y hy φ hφ hp e,hF.d.law p q g y hy φ hφ hp e,e.self_of_nhds,
      M.form_move])

/-- The derivatives of an affine function and of the connection at the centre of a chart. -/
def Metric.affineJet (M : K.Metric P) (hF : K.Affine P.ρ F) (p : X) : AffineJet K.E E where
  Q := (M.conn.val p 0).toLinearMap
  D := lin₂ (fderiv ℝ (M.conn.val p) 0)
  b := (K.slope F p 0).toLinearMap
  Db := lin₂ (fderiv ℝ (K.slope F p) 0)
  D2b := lin₃ (hess (K.slope F p) 0)
  symm v w := hess_symm (at_two isOpen_ball (hF.smooth p) (centre_mem p)) v w
  symm₁ m v w := congrArg (fun T : K.E →L[ℝ] E => T w)
    (hess_symm (at_two isOpen_ball (hF.d.smooth p) (centre_mem p)) m v)
  symm₂ m v w := by
    have h0 := centre_mem (K := K) p
    have dd : HasFDerivAt (fderiv ℝ (K.slope F p)) (hess (K.slope F p) 0) 0 :=
      hess_deriv (at_two isOpen_ball (hF.d.smooth p) h0)
    have d : ∀ v w, HasFDerivAt (fun y => fderiv ℝ (K.slope F p) y v w)
        ((ContinuousLinearMap.apply ℝ E w).comp
          ((ContinuousLinearMap.apply ℝ (K.E →L[ℝ] E) v).comp (hess (K.slope F p) 0))) 0 :=
      fun v w => by
        have h := (ContinuousLinearMap.apply ℝ (K.E →L[ℝ] E) v).hasFDerivAt
          (x := fderiv ℝ (K.slope F p) 0)
        exact (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (0 : K.E) (h.comp (0 : K.E) dd)
    have e : (fun y => fderiv ℝ (K.slope F p) y v w) =ᶠ[𝓝 0]
        fun y => fderiv ℝ (K.slope F p) y w v := by
      filter_upwards [isOpen_ball.mem_nhds h0] with y hy
      exact hess_symm (at_two isOpen_ball (hF.smooth p) hy) v w
    exact congrArg (fun T : K.E →L[ℝ] E => T m)
      ((d v w).unique ((d w v).congr_of_eventuallyEq e))

/-- The metric at a point as a bilinear form. -/
def Metric.bil (M : K.Metric P) (p : X) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
  (fun v w => ⟪op (M.H p) v,w⟫) (fun v v' w => by rw [map_add,inner_add_left])
  (fun r v w => by rw [map_smul,real_inner_smul_left]; rfl) (fun v w w' => inner_add_right _ _ _)
  fun r v w => by rw [real_inner_smul_right]; rfl

theorem Metric.affineJet_R (M : K.Metric P) (hF : K.Affine P.ρ F) (p : X) (v w : K.E) :
    (M.affineJet hF p).R v w = hop (K.slope F p) (M.conn.val p) 0 v w := rfl

/-- The divergence of the one-form in terms of the derivatives at the centre. -/
theorem Metric.hopOne_div (M : K.Metric P) (hF : K.Affine P.ρ F) (p : X) :
    (M.hopOne hF).div p = ∑ k, ∑ l,
      (M.bil p ((M.affineJet hF p).Q (bas K.E l) ((M.affineJet hF p).R (bas K.E k) (bas K.E l)))
        ((M.affineJet hF p).b (bas K.E k))+
      M.bil p ((M.affineJet hF p).R' (bas K.E l) (bas K.E k) (bas K.E l))
        ((M.affineJet hF p).b (bas K.E k))+
      M.bil p ((M.affineJet hF p).R (bas K.E k) (bas K.E l))
        ((M.affineJet hF p).Db (bas K.E l) (bas K.E k))) := by
  have h0 := centre_mem (K := K) p
  have cp := K.centre p
  have a0 : ∀ v : K.E, re (K.a p 0) v = v := fun v => by rw [K.one]; rfl
  have dH : HasFDerivAt (fun x => op (M.H (K.c p x)))
      ((op (J := J)).comp (fderiv ℝ (M.chart p) 0)) 0 :=
    (op (J := J)).hasFDerivAt.comp (0 : K.E) ((M.smooth.at p h0).differentiableAt
      (by simp)).hasFDerivAt
  have db : HasFDerivAt (K.slope F p) (fderiv ℝ (K.slope F p) 0) 0 := (hF.d.diff p h0).hasFDerivAt
  have each : ∀ l k, ∃ L : K.E →L[ℝ] ℝ, HasFDerivAt (fun x => ⟪op (M.H (K.c p x))
      (hop (K.slope F p) (M.conn.val p) x (re (K.a p x) (bas K.E k)) (bas K.E l)),
        K.slope F p x (bas K.E k)⟫) L 0 ∧ ∀ m, L m =
      M.bil p ((M.affineJet hF p).Q m ((M.affineJet hF p).R (bas K.E k) (bas K.E l)))
        ((M.affineJet hF p).b (bas K.E k))+
      M.bil p ((M.affineJet hF p).R' m (bas K.E k) (bas K.E l))
        ((M.affineJet hF p).b (bas K.E k))+
      M.bil p ((M.affineJet hF p).R (bas K.E k) (bas K.E l))
        ((M.affineJet hF p).Db m (bas K.E k)) := by
    intro l k
    obtain ⟨L,d₁,e₁⟩ := hop_has isOpen_ball (hF.d.smooth p) (M.conn.smooth p) h0
      (K.flat_vec p (bas K.E k)) (bas K.E l)
    have d₂ : HasFDerivAt (fun x => K.slope F p x (bas K.E k))
        ((ContinuousLinearMap.apply ℝ E (bas K.E k)).comp (fderiv ℝ (K.slope F p) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ E (bas K.E k)).hasFDerivAt.comp (0 : K.E) db
    refine ⟨_,(dH.clm_apply d₁).inner ℝ d₂,fun m => ?_⟩
    change ⟪op (M.H (K.c p 0)) (hop (K.slope F p) (M.conn.val p) 0 (re (K.a p 0) (bas K.E k))
      (bas K.E l)),fderiv ℝ (K.slope F p) 0 m (bas K.E k)⟫+
        ⟪op (M.H (K.c p 0)) (L m)+op (fderiv ℝ (M.chart p) 0 m) (hop (K.slope F p) (M.conn.val p) 0
          (re (K.a p 0) (bas K.E k)) (bas K.E l)),K.slope F p 0 (bas K.E k)⟫ = _
    rw [cp,e₁,a0,M.op_deriv,inner_add_left]
    change ⟪op (M.H p) ((M.affineJet hF p).R (bas K.E k) (bas K.E l)),
      (M.affineJet hF p).Db m (bas K.E k)⟫+(⟪op (M.H p) ((M.affineJet hF p).R' m (bas K.E k)
        (bas K.E l)),(M.affineJet hF p).b (bas K.E k)⟫+⟪op (M.H p) ((M.affineJet hF p).Q m
          ((M.affineJet hF p).R (bas K.E k) (bas K.E l))),(M.affineJet hF p).b (bas K.E k)⟫) =
      ⟪op (M.H p) ((M.affineJet hF p).Q m
          ((M.affineJet hF p).R (bas K.E k) (bas K.E l))),(M.affineJet hF p).b (bas K.E k)⟫+
        ⟪op (M.H p) ((M.affineJet hF p).R' m (bas K.E k) (bas K.E l)),
          (M.affineJet hF p).b (bas K.E k)⟫+
        ⟪op (M.H p) ((M.affineJet hF p).R (bas K.E k) (bas K.E l)),
          (M.affineJet hF p).Db m (bas K.E k)⟫
    ring
  choose L dL eL using each
  have s : ∀ l, HasFDerivAt (fun x => M.hopForm (F := F) p x (bas K.E l)) (∑ k, L l k) 0 :=
    fun l => by
      change HasFDerivAt (fun x => ∑ k, ⟪op (M.H (K.c p x)) (hop (K.slope F p) (M.conn.val p) x
        (re (K.a p x) (bas K.E k)) (bas K.E l)),K.slope F p x (bas K.E k)⟫) (∑ k, L l k) 0
      exact HasFDerivAt.fun_sum fun k _ => dL l k
  refine (OneForm.of_div s).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ => eL l k _

/-- Solutions of the harmonic equation with an affine action are pluriharmonic. -/
theorem Metric.affine_pluri (M : K.Metric P) (hM : M.Flat) (hF : K.Affine P.ρ F)
    (h : ∀ p, M.box F p = 0) (p : X) (v w : K.E) :
    hop (K.slope F p) (M.conn.val p) 0 v w = 0 := by
  have id : ∀ p, (M.hopOne hF).div p = ∑ k, ∑ l,
      M.bil p ((M.affineJet hF p).R (bas K.E k) (bas K.E l))
        ((M.affineJet hF p).R (bas K.E k) (bas K.E l)) := fun p => by
    rw [M.hopOne_div]
    refine (M.affineJet hF p).square (M.bil p) (fun u v w => M.sa_centre p u v w) (fun v w => ?_)
      (box_deriv M hF h p)
    have := M.pluri hM p w v
    rw [lev,add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  have nn : ∀ p k l, 0 ≤ M.bil p ((M.affineJet hF p).R (bas K.E k) (bas K.E l))
      ((M.affineJet hF p).R (bas K.E k) (bas K.E l)) := fun p k l => Pos.nonneg (M.pos p) _
  have z := (M.hopOne hF).vanish (fun p => by
    rw [id]; exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn p k l) p
  rw [id,Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn p k l] at z
  have each : ∀ k l, hop (K.slope F p) (M.conn.val p) 0 (bas K.E k) (bas K.E l) = 0 := fun k l => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => nn p k l).mp (z k (Finset.mem_univ k)) l
      (Finset.mem_univ l)
    by_contra nz
    exact (M.pos p _ nz).ne' this
  have all : hopL (K.slope F p) (M.conn.val p) 0 = 0 := by
    refine (bas K.E).toBasis.ext fun k => (bas K.E).toBasis.ext fun l => ?_
    rw [OrthonormalBasis.coe_toBasis]
    exact each k l
  exact congrArg (fun T : K.E →ₗ[ℝ] K.E →ₗ[ℝ] E => T v w) all

/-- Pluriharmonic functions satisfy the harmonic equation. -/
theorem Metric.box_of_pluri (M : K.Metric P) {F : X → E} {p : X}
    (h : ∀ v w, hop (K.slope F p) (M.conn.val p) 0 v w = 0) : M.box F p = 0 := by
  have t := hop_trace (b := K.slope F p) (Q := M.conn.val p) (frame_one (W := K.E)) 0
  rw [Finset.sum_eq_zero fun k _ => h _ _] at t
  exact t.symm
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
