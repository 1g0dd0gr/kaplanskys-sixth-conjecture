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

public import LeanK6.Rigidity.HarmonicForms.Parallel

@[expose] public section

set_option autoImplicit false

/-! §4.1. Functions with values in a representation which transform by an
affine action, and the harmonic equation for them with respect to a
harmonic metric. Solutions are pluriharmonic, and equivariant solutions
are constant. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

section Derivative
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (K) in
/-- The derivative in a normal chart. -/
def slope (F : X → V) (p : X) (x : K.E) : K.E →L[ℝ] V := fderiv ℝ (fun x => F (K.c p x)) x

variable (K) in
/-- Smooth functions which transform by an affine action. -/
structure Affine (ρ : Γ →* (V →L[ℝ] V)) (F : X → V) : Prop where
  smooth : K.Smooth F
  move : ∀ g, ∃ c, ∀ p, F (g • p) = ρ g (F p)+c

variable {ρ : Γ →* (V →L[ℝ] V)} {F G : X → V}

theorem Affine.of_equiv (hF : K.Smooth F) (h : ∀ g p, F (g • p) = ρ g (F p)) : K.Affine ρ F :=
  ⟨hF,fun g => ⟨0,fun p => by rw [h,add_zero]⟩⟩

theorem Affine.add (hF : K.Affine ρ F) (hG : K.Affine ρ G) : K.Affine ρ fun p => F p+G p :=
  ⟨fun p => (hF.smooth p).add (hG.smooth p),fun g => by
    obtain ⟨c,hc⟩ := hF.move g
    obtain ⟨d,hd⟩ := hG.move g
    exact ⟨c+d,fun p => by rw [hc,hd,map_add]; abel⟩⟩

theorem Affine.map {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ρ' : Γ →* (V' →L[ℝ] V')}
    (hF : K.Affine ρ F) (T : V →L[ℝ] V') (hT : ∀ g v, T (ρ g v) = ρ' g (T v)) :
    K.Affine ρ' fun p => T (F p) :=
  ⟨hF.smooth.map T,fun g => by
    obtain ⟨c,hc⟩ := hF.move g
    exact ⟨T c,fun p => by rw [hc,map_add,hT]⟩⟩

/-- The derivative as an equivariant one-form. -/
def Affine.d (hF : K.Affine ρ F) : K.Field fun g => ρ g where
  val := K.slope F
  smooth p := (hF.smooth p).fderiv_of_isOpen isOpen_ball (by simp)
  law p q g y hy φ hφ hp e w := by
    obtain ⟨c,hc⟩ := hF.move g
    have e' : (fun z => F (K.c q z)) =ᶠ[𝓝 y] fun z => ρ g (F (K.c p (φ z)))+c := by
      filter_upwards [e] with z hz
      rw [hz,hc]
    have d₁ : HasFDerivAt (fun x => F (K.c p x)) (K.slope F p (φ y)) (φ y) :=
      ((hF.smooth.at p hp).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.self_of_nhds.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₃ := ((ρ g).hasFDerivAt.comp y (d₁.comp y d₂)).add_const c
    change fderiv ℝ (fun z => F (K.c q z)) y w = _
    rw [e'.fderiv_eq]
    exact congrArg (fun T : K.E →L[ℝ] V => T w) d₃.fderiv

theorem slope_add (hF : K.Smooth F) (hG : K.Smooth G) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) :
    K.slope (fun p => F p+G p) p x = K.slope F p x+K.slope G p x :=
  fderiv_fun_add ((hF.at p hx).differentiableAt (by simp)) ((hG.at p hx).differentiableAt (by simp))

theorem slope_map {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (T : V →L[ℝ] V')
    (hF : K.Smooth F) (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    K.slope (fun p => T (F p)) p x = T.comp (K.slope F p x) :=
  (T.hasFDerivAt.comp x ((hF.at p hx).differentiableAt (by simp)).hasFDerivAt).fderiv
end Derivative

section Equation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J}

open Form

/-- The harmonic operator at a point. -/
def Metric.box (M : K.Metric P) (F : X → E) (p : X) : E :=
  ∑ k, (hess (fun x => F (K.c p x)) 0 (bas K.E k) (bas K.E k)+
    M.conn.val p 0 (bas K.E k) (K.slope F p 0 (bas K.E k)))

theorem hess_add {F G : X → E} (hF : K.Smooth F) (hG : K.Smooth G) (p : X) :
    hess (fun x => F (K.c p x)+G (K.c p x)) 0 =
      hess (fun x => F (K.c p x)) 0+hess (fun x => G (K.c p x)) 0 := by
  have h0 := centre_mem (K := K) p
  have e : fderiv ℝ (fun x => F (K.c p x)+G (K.c p x)) =ᶠ[𝓝 0]
      fun x => K.slope F p x+K.slope G p x := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx using slope_add hF hG p hx
  have d : ∀ {F : X → E}, K.Smooth F → DifferentiableAt ℝ (K.slope F p) 0 := fun hF =>
    (((hF p).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).contDiffAt
      (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  exact e.fderiv_eq.trans (fderiv_fun_add (d hF) (d hG))

theorem hess_map {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {F : X → V} (T : V →L[ℝ] V') (hF : K.Smooth F) (p : X) (v w : K.E) :
    hess (fun x => T (F (K.c p x))) 0 v w = T (hess (fun x => F (K.c p x)) 0 v w) := by
  have h0 := centre_mem (K := K) p
  have e : fderiv ℝ (fun x => T (F (K.c p x))) =ᶠ[𝓝 0] fun x => T.comp (K.slope F p x) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx using slope_map T hF p hx
  have d : HasFDerivAt (K.slope F p) (hess (fun x => F (K.c p x)) 0) 0 :=
    ((((hF p).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).contDiffAt
      (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have d' := (ContinuousLinearMap.compL ℝ K.E V V' T).hasFDerivAt.comp (0 : K.E) d
  rw [hess,e.fderiv_eq]
  exact congrArg (fun B : K.E →L[ℝ] K.E →L[ℝ] V' => B v w) d'.fderiv

theorem Metric.box_add (M : K.Metric P) {F G : X → E} (hF : K.Smooth F) (hG : K.Smooth G) (p : X) :
    M.box (fun p => F p+G p) p = M.box F p+M.box G p := by
  rw [Metric.box,Metric.box,Metric.box,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hess_add hF hG,slope_add hF hG p (centre_mem p),add_apply,add_apply,add_apply,map_add]
  abel

/-- The harmonic operator is compatible with equivariant maps between harmonic metrics. -/
theorem Metric.box_map {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {J' : E' →L[ℝ] E'} {P' : Pair Γ J'} {M : K.Metric P} (hM : M.Flat)
    {M' : K.Metric P'} (hM' : M'.Flat) {T : E →L[ℝ] E'} (hT : ∀ g v, T (P.ρ g v) = P'.ρ g (T v))
    {F : X → E} (hF : K.Smooth F) (p : X) : M'.box (fun p => T (F p)) p = T (M.box F p) := by
  rw [Metric.box,Metric.box,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hess_map T hF,slope_map T hF p (centre_mem p),map_add]
  change _+M'.conn.val p 0 (bas K.E k) (T (K.slope F p 0 (bas K.E k))) = _
  rw [parallel_apply M M' hT hM hM']

/-- The product of an equivariant function with the derivative of an affine one. -/
def Metric.pairing (M : K.Metric P) {u F : X → E} (su : K.Smooth u)
    (hu : ∀ g p, u (g • p) = P.ρ g (u p)) (hF : K.Affine P.ρ F) : K.OneForm := OneForm.of
  (fun p x => ((innerSL ℝ (op (M.H (K.c p x)) (u (K.c p x)))).comp (K.slope F p x)).toLinearMap)
  (fun p v => by
    have h₁ : ContDiffOn ℝ ∞ (fun x => op (M.H (K.c p x)) (u (K.c p x))) (ball 0 (K.r p)) :=
      (op_smooth.comp_contDiffOn (M.smooth p)).clm_apply (su p)
    exact ContDiffOn.inner (𝕜 := ℝ) h₁ ((hF.d.smooth p).clm_apply contDiffOn_const))
  (fun p q g y hy φ hφ hp e w => by
    change ⟪op (M.H (K.c q y)) (u (K.c q y)),hF.d.val q y w⟫ =
      ⟪op (M.H (K.c p (φ y))) (u (K.c p (φ y))),hF.d.val p (φ y) (fderiv ℝ φ y w)⟫
    rw [hF.d.law p q g y hy φ hφ hp e,e.self_of_nhds,hu,M.form_move])

/-- The derivative of a metric in terms of its connection. -/
theorem Metric.op_deriv (M : K.Metric P) (p : X) (v : K.E) :
    op (fderiv ℝ (M.chart p) 0 v) = op (M.H p)*M.conn.val p 0 v := by
  have c : M.chart p 0 = M.H p := congrArg M.H (K.centre p)
  change _ = op (M.H p)*(op (inv (M.chart p 0))*op (fderiv ℝ (M.chart p) 0 v))
  rw [c]
  exact (ContinuousLinearMap.ext fun v => Pos.right (M.pos p) _).symm

theorem Metric.sa_centre (M : K.Metric P) (p : X) (x : K.E) (v w : E) :
    ⟪op (M.H p) (M.conn.val p 0 x v),w⟫ = ⟪op (M.H p) v,M.conn.val p 0 x w⟫ := by
  have s := M.sa p 0 x
  have c : M.chart p 0 = M.H p := congrArg M.H (K.centre p)
  rw [c] at s
  exact s v w

theorem Metric.pairing_div (M : K.Metric P) {u F : X → E} (su : K.Smooth u)
    (hu : ∀ g p, u (g • p) = P.ρ g (u p)) (hF : K.Affine P.ρ F) (p : X) :
    (M.pairing su hu hF).div p = ∑ k, ⟪op (M.H p) (K.slope u p 0 (bas K.E k)),
      K.slope F p 0 (bas K.E k)⟫+⟪op (M.H p) (u p),M.box F p⟫ := by
  have h0 := centre_mem (K := K) p
  have cp := K.centre p
  have dH : HasFDerivAt (fun x => op (M.H (K.c p x)))
      ((op (J := J)).comp (fderiv ℝ (M.chart p) 0)) 0 :=
    (op (J := J)).hasFDerivAt.comp (0 : K.E) ((M.smooth.at p h0).differentiableAt
      (by simp)).hasFDerivAt
  have du : HasFDerivAt (fun x => u (K.c p x)) (K.slope u p 0) 0 :=
    ((su.at p h0).differentiableAt (by simp)).hasFDerivAt
  have dF : HasFDerivAt (K.slope F p) (hess (fun x => F (K.c p x)) 0) 0 :=
    (hF.d.diff p h0).hasFDerivAt
  have each : ∀ k, HasFDerivAt (fun x => ⟪op (M.H (K.c p x)) (u (K.c p x)),
      K.slope F p x (bas K.E k)⟫) _ 0 := fun k =>
    (dH.clm_apply du).inner ℝ (((ContinuousLinearMap.apply ℝ E (bas K.E k)).hasFDerivAt).comp
      (0 : K.E) dF)
  refine (OneForm.of_div each).trans ?_
  rw [Metric.box,inner_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪op (M.H (K.c p 0)) (u (K.c p 0)),hess (fun x => F (K.c p x)) 0 (bas K.E k) (bas K.E k)⟫+
    ⟪op (M.H (K.c p 0)) (K.slope u p 0 (bas K.E k))+
      op (fderiv ℝ (M.chart p) 0 (bas K.E k)) (u (K.c p 0)),K.slope F p 0 (bas K.E k)⟫ = _
  rw [cp,M.op_deriv,inner_add_left,inner_add_right]
  change _+(_+⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p)),_⟫) = _
  rw [M.sa_centre]; ring

/-- Equivariant solutions of the harmonic equation are constant. -/
theorem Metric.rigid (M : K.Metric P) {u : X → E} (su : K.Smooth u)
    (hu : ∀ g p, u (g • p) = P.ρ g (u p)) (h : ∀ p, M.box u p = 0) (p q : X) : u p = u q := by
  have hF := Affine.of_equiv su hu
  have d : ∀ p, (M.pairing su hu hF).div p = ∑ k, ⟪op (M.H p) (K.slope u p 0 (bas K.E k)),
      K.slope u p 0 (bas K.E k)⟫ := fun p => by
    rw [M.pairing_div,h,inner_zero_right,add_zero]
  have nn : ∀ p k, 0 ≤ ⟪op (M.H p) (K.slope u p 0 (bas K.E k)),K.slope u p 0 (bas K.E k)⟫ :=
    fun p k => Pos.nonneg (M.pos p) _
  refine constant su (fun p => ?_) p q
  have z := (M.pairing su hu hF).vanish (fun p => by
    rw [d]; exact Finset.sum_nonneg fun k _ => nn p k) p
  rw [d,Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn p k] at z
  refine ContinuousLinearMap.ext fun v => ?_
  change K.slope u p 0 v = 0
  rw [← (bas K.E).sum_repr' v,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : K.slope u p 0 (bas K.E k) = 0 := by
    by_contra nz
    exact (M.pos p _ nz).ne' (z k (Finset.mem_univ k))
  rw [map_smul,this,smul_zero]
end Equation

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
