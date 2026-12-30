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

public import LeanK6.Rigidity.HarmonicForms.Closed

@[expose] public section

set_option autoImplicit false

/-! §4.1. The correction of a one-form with values in a representation with
a harmonic metric. When the part of type (1,0) of the derivative of the form
is closed, an exact form can be subtracted so that this part vanishes. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

namespace CurlJet
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : CurlJet W E)

/-- The trace of the curl. -/
theorem trace_eq : (1/2 : ℝ) • ∑ k, s.T (bas W k) (turn W (bas W k)) =
    ∑ k, (s.Db (bas W k) (bas W k)+s.Q (bas W k) (s.b (bas W k)))+
      s.j (∑ k, s.Db (bas W k) (turn W (bas W k))) := by
  have r₁ := rot (W := W) (fun x y => s.Db x y+s.Q x (s.b y))
    (fun x y z => by simp only [map_add,LinearMap.add_apply,add_apply]; abel)
    (fun r x z => by simp only [map_smul,LinearMap.smul_apply,smul_apply,smul_add])
    (fun z x y => by simp only [map_add]; abel)
    (fun r z x => by simp only [map_smul,smul_add])
  have r₂ := rot_one (W := W) (fun x y => s.Db x y)
    (fun x y z => by rw [map_add,LinearMap.add_apply])
    (fun r x z => by rw [map_smul,LinearMap.smul_apply])
    (fun z x y => by rw [map_add]) (fun r z x => by rw [map_smul])
  have e : ∀ k, s.T (bas W k) (turn W (bas W k)) =
      (s.Db (turn W (bas W k)) (turn W (bas W k))+s.Q (turn W (bas W k)) (s.b (turn W (bas W k))))+
        (s.Db (bas W k) (bas W k)+s.Q (bas W k) (s.b (bas W k)))+
          s.j (s.Db (bas W k) (turn W (bas W k))-s.Db (turn W (bas W k)) (bas W k)) := fun k => by
    rw [T,turn_turn]
    simp only [map_neg,LinearMap.neg_apply,neg_apply]
    abel
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,r₁,← map_sum,Finset.sum_sub_distrib,r₂,
    sub_neg_eq_add,map_add]
  module
end CurlJet

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P) {j : E →L[ℝ] E}

open Form

section Jet
variable (hM : M.Flat) (jQ : ∀ p x u a, j (M.conn.val p x u a) = M.conn.val p x u (j a))
  (ξ : K.Field fun g => P.ρ g)

/-- The derivatives of a form and of the connection at the centre of a chart. -/
def Metric.curlJet (p : X) : CurlJet K.E E where
  j := j
  Q := (M.conn.val p 0).toLinearMap
  D := lin₂ (fderiv ℝ (M.conn.val p) 0)
  b := (ξ.val p 0).toLinearMap
  Db := lin₂ (fderiv ℝ (ξ.val p) 0)
  D2b := lin₃ (hess (ξ.val p) 0)
  symm m v w := congrArg (fun T : K.E →L[ℝ] E => T w)
    (hess_symm (at_two isOpen_ball (ξ.smooth p) (centre_mem p)) m v)
  comm v a := jQ p 0 v a
  curl v w := logd_curl isOpen_ball (M.smooth p) (fun _ _ => M.pos _) (centre_mem p) v w
  pluri v w := M.pluri hM p v w

theorem Metric.curlJet_T (p : X) (v w : K.E) :
    (M.curlJet hM jQ ξ p).T v w = tor j (M.conn.val p) (ξ.val p) 0 v w := rfl

theorem Metric.curlJet_T' (p : X) {r : K.E → K.E} (hr : HasFDerivAt r (0 : K.E →L[ℝ] K.E) 0)
    (w : K.E) : ∃ L : K.E →L[ℝ] E, HasFDerivAt
      (fun y => tor j (M.conn.val p) (ξ.val p) y (r y) w) L 0 ∧
        ∀ m, L m = (M.curlJet hM jQ ξ p).T' m (r 0) w :=
  tor_has isOpen_ball (ξ.smooth p) (M.conn.smooth p) (centre_mem p) hr w

include hM jQ in
theorem Metric.rest_eq (p : X) : M.rest j ξ p =
    ∑ k, (fderiv ℝ (ξ.val p) 0 (bas K.E k) (bas K.E k)+
      M.conn.val p 0 (bas K.E k) (ξ.val p 0 (bas K.E k)))+
        j (∑ k, fderiv ℝ (ξ.val p) 0 (bas K.E k) (turn K.E (bas K.E k))) :=
  (M.curlJet hM jQ ξ p).trace_eq

include hM jQ in
/-- The trace of the curl of an exact form. -/
theorem Metric.rest_d {v : X → E} (hv : K.Affine P.ρ v) (p : X) :
    M.rest j hv.d p = M.box v p := by
  rw [M.rest_eq hM jQ hv.d p]
  have z := AffineJet.rot_symm (lin₂ (hess (fun x => v (K.c p x)) 0)) fun a b =>
    hess_symm (at_two isOpen_ball (hv.smooth p) (centre_mem p)) a b
  change _+j (∑ k, lin₂ (hess (fun x => v (K.c p x)) 0) (bas K.E k) (turn K.E (bas K.E k))) = _
  rw [z,map_zero,add_zero]
  rfl

/-- The product of a form with an invariant vector. -/
def Metric.pairOne (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) {a : E} (ha : ∀ g, P.ρ g a = a) :
    K.OneForm := OneForm.of
  (fun p x => ((innerSL ℝ (op (M.H (K.c p x)) a)).comp
    (ξ.val p x+j.comp ((ξ.val p x).comp (turnL K.E)))).toLinearMap)
  (fun p v => by
    have h₁ : ContDiffOn ℝ ∞ (fun x => op (M.H (K.c p x)) a) (ball 0 (K.r p)) :=
      (op_smooth.comp_contDiffOn (M.smooth p)).clm_apply contDiffOn_const
    exact ContDiffOn.inner (𝕜 := ℝ) h₁ (((ξ.smooth p).clm_apply contDiffOn_const).add
      (j.contDiff.comp_contDiffOn ((ξ.smooth p).clm_apply contDiffOn_const))))
  (fun p q g y hy φ hφ hp e w => by
    change ⟪op (M.H (K.c q y)) a,ξ.val q y w+j (ξ.val q y (turn K.E w))⟫ =
      ⟪op (M.H (K.c p (φ y))) a,ξ.val p (φ y) (fderiv ℝ φ y w)+
        j (ξ.val p (φ y) (turn K.E (fderiv ℝ φ y w)))⟫
    rw [ξ.law p q g y hy φ hφ hp e,ξ.law p q g y hy φ hφ hp e,fderiv_turn hφ.self_of_nhds,jρ,
      ← map_add,e.self_of_nhds,← M.form_move g (K.c p (φ y)) a,ha])

include hM jQ in
theorem Metric.pairOne_div (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) {a : E}
    (ha : ∀ g, P.ρ g a = a) (p : X) :
    (M.pairOne ξ jρ ha).div p = ⟪op (M.H p) a,M.rest j ξ p⟫ := by
  have h0 := centre_mem (K := K) p
  have cp := K.centre p
  have dH : HasFDerivAt (fun x => op (M.H (K.c p x)))
      ((op (J := J)).comp (fderiv ℝ (M.chart p) 0)) 0 :=
    (op (J := J)).hasFDerivAt.comp (0 : K.E) ((M.smooth.at p h0).differentiableAt
      (by simp)).hasFDerivAt
  have dξ : HasFDerivAt (ξ.val p) (fderiv ℝ (ξ.val p) 0) 0 := (ξ.diff p h0).hasFDerivAt
  have at' : ∀ v, HasFDerivAt (fun x => ξ.val p x v) _ 0 := fun v =>
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt).comp (0 : K.E) dξ
  have each : ∀ k, HasFDerivAt (fun x => ⟪op (M.H (K.c p x)) a,ξ.val p x (bas K.E k)+
      j (ξ.val p x (turn K.E (bas K.E k)))⟫) _ 0 := fun k =>
    (dH.clm_apply (hasFDerivAt_const a (0 : K.E))).inner ℝ ((at' (bas K.E k)).add
      (j.hasFDerivAt.comp (0 : K.E) (at' (turn K.E (bas K.E k)))))
  refine (OneForm.of_div each).trans ?_
  rw [M.rest_eq hM jQ,map_sum,← Finset.sum_add_distrib,inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪op (M.H (K.c p 0)) a,fderiv ℝ (ξ.val p) 0 (bas K.E k) (bas K.E k)+
      j (fderiv ℝ (ξ.val p) 0 (bas K.E k) (turn K.E (bas K.E k)))⟫+
    ⟪op (M.H (K.c p 0)) 0+op (fderiv ℝ (M.chart p) 0 (bas K.E k)) a,_⟫ = _
  rw [cp,M.op_deriv,map_zero,zero_add]
  change _+⟪op (M.H p) (M.conn.val p 0 (bas K.E k) a),_⟫ = _
  rw [M.fixed hM ha,map_zero,inner_zero_left,add_zero,inner_add_right,inner_add_right,
    inner_add_right,← M.sa_centre,M.fixed hM ha,map_zero,inner_zero_left,add_zero]
end Jet

section Square
variable (M : K.Metric P) (j : E →L[ℝ] E) (ξ : K.Field fun g => P.ρ g)

/-- The one-form whose divergence is half of the square of the curl. -/
def Metric.torForm (p : X) (x : K.E) : K.E →ₗ[ℝ] ℝ where
  toFun u := ∑ l, (⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x (re (K.a p x) (bas K.E l))
    (turn K.E u)),ξ.val p x (bas K.E l)⟫-⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E l)) u),j (ξ.val p x (bas K.E l))⟫)
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add (turn K.E),tor_add',tor_add',map_add,map_add,inner_add_left,inner_add_left]; ring
  map_smul' r u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul (turn K.E),tor_smul',tor_smul',map_smul,map_smul,real_inner_smul_left,
      real_inner_smul_left,RingHom.id_apply,smul_eq_mul]; ring

/-- The one-form as an invariant one-form. -/
def Metric.torOne (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) : K.OneForm :=
  OneForm.of (M.torForm j ξ) (fun p v => by
    have s : ∀ l u, ContDiffOn ℝ ∞ (fun x => op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x
        (re (K.a p x) (bas K.E l)) u)) (ball 0 (K.r p)) := fun l u =>
      (op_smooth.comp_contDiffOn (M.smooth p)).clm_apply
        (tor_smooth isOpen_ball (ξ.smooth p) (M.conn.smooth p) (K.vec_smooth p _) u)
    have t : ∀ l, ContDiffOn ℝ ∞ (fun x => ξ.val p x (bas K.E l)) (ball 0 (K.r p)) := fun l =>
      (ξ.smooth p).clm_apply contDiffOn_const
    change ContDiffOn ℝ ∞ (fun x => ∑ l, (⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E l)) (turn K.E v)),ξ.val p x (bas K.E l)⟫-⟪op (M.H (K.c p x))
        (tor j (M.conn.val p) (ξ.val p) x (re (K.a p x) (bas K.E l)) v),
          j (ξ.val p x (bas K.E l))⟫)) (ball 0 (K.r p))
    exact ContDiffOn.sum fun l _ => (ContDiffOn.inner (𝕜 := ℝ) (s l (turn K.E v)) (t l)).sub
      (ContDiffOn.inner (𝕜 := ℝ) (s l v) (j.contDiff.comp_contDiffOn (t l))))
    (fun p q g y hy φ hφ hp e w => by
    have l := K.metric_law hy hφ.self_of_nhds hp e
    let b : K.E → K.E → X → K.E →ₗ[ℝ] K.E →ₗ[ℝ] ℝ := fun x η p => LinearMap.mk₂ ℝ
      (fun v u => ⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x v (turn K.E η)),ξ.val p x u⟫-
        ⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x v η),j (ξ.val p x u)⟫)
      (fun v v' u => by
        rw [tor_add,tor_add,map_add,map_add,inner_add_left,inner_add_left]; ring)
      (fun r v u => by
        rw [tor_smul,tor_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,
          smul_eq_mul]; ring)
      (fun v u u' => by rw [map_add,map_add,inner_add_right,inner_add_right]; ring)
      (fun r v u => by
        rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right,smul_eq_mul]; ring)
    refine trace_law (b := b y w q) (b' := b (φ y) (fderiv ℝ φ y w) p)
      (K.symm q y hy) (K.semidef q hy) hφ.self_of_nhds l fun v u => ?_
    change ⟪op (M.H (K.c q y)) (tor j (M.conn.val q) (ξ.val q) y v (turn K.E w)),ξ.val q y u⟫-
        ⟪op (M.H (K.c q y)) (tor j (M.conn.val q) (ξ.val q) y v w),j (ξ.val q y u)⟫ =
      ⟪op (M.H (K.c p (φ y))) (tor j (M.conn.val p) (ξ.val p) (φ y) (fderiv ℝ φ y v)
        (turn K.E (fderiv ℝ φ y w))),ξ.val p (φ y) (fderiv ℝ φ y u)⟫-
      ⟪op (M.H (K.c p (φ y))) (tor j (M.conn.val p) (ξ.val p) (φ y) (fderiv ℝ φ y v)
        (fderiv ℝ φ y w)),j (ξ.val p (φ y) (fderiv ℝ φ y u))⟫
    rw [M.tor_law jρ ξ hy hφ hp e,M.tor_law jρ ξ hy hφ hp e,ξ.law p q g y hy φ hφ hp e,
      fderiv_turn hφ.self_of_nhds,e.self_of_nhds,jρ,M.form_move,M.form_move])

variable {j}

/-- The divergence of the one-form in terms of the derivatives at the centre. -/
theorem Metric.torOne_div (hM : M.Flat)
    (jQ : ∀ p x u a, j (M.conn.val p x u a) = M.conn.val p x u (j a))
    (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) (p : X) :
    (M.torOne j ξ jρ).div p = ∑ k, ∑ l,
      ((M.bil p ((M.curlJet hM jQ ξ p).T' (bas K.E k) (bas K.E k) (bas K.E l)+
          (M.curlJet hM jQ ξ p).Q (bas K.E k) ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l)))
          ((M.curlJet hM jQ ξ p).j ((M.curlJet hM jQ ξ p).b (bas K.E l)))+
        M.bil p ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l)) ((M.curlJet hM jQ ξ p).j
          ((M.curlJet hM jQ ξ p).Db (bas K.E k) (bas K.E l))))-
      (M.bil p ((M.curlJet hM jQ ξ p).T' (bas K.E k) (turn K.E (bas K.E k)) (bas K.E l)+
          (M.curlJet hM jQ ξ p).Q (bas K.E k) ((M.curlJet hM jQ ξ p).T (turn K.E (bas K.E k))
            (bas K.E l))) ((M.curlJet hM jQ ξ p).b (bas K.E l))+
        M.bil p ((M.curlJet hM jQ ξ p).T (turn K.E (bas K.E k)) (bas K.E l))
          ((M.curlJet hM jQ ξ p).Db (bas K.E k) (bas K.E l)))) := by
  have h0 := centre_mem (K := K) p
  have cp := K.centre p
  set s := M.curlJet hM jQ ξ p with hs
  have a0 : ∀ v : K.E, re (K.a p 0) v = v := fun v => by rw [K.one]; rfl
  have dH : HasFDerivAt (fun x => op (M.H (K.c p x)))
      ((op (J := J)).comp (fderiv ℝ (M.chart p) 0)) 0 :=
    (op (J := J)).hasFDerivAt.comp (0 : K.E) ((M.smooth.at p h0).differentiableAt
      (by simp)).hasFDerivAt
  have dξ : HasFDerivAt (ξ.val p) (fderiv ℝ (ξ.val p) 0) 0 := (ξ.diff p h0).hasFDerivAt
  have half : ∀ (T : E →L[ℝ] E) (l) (u : K.E), ∃ L : K.E →L[ℝ] ℝ, HasFDerivAt
      (fun x => ⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x (re (K.a p x) (bas K.E l)) u),
        T (ξ.val p x (bas K.E l))⟫) L 0 ∧ ∀ m, L m =
      -(M.bil p (s.T' m u (bas K.E l)+s.Q m (s.T u (bas K.E l))) (T (s.b (bas K.E l)))+
        M.bil p (s.T u (bas K.E l)) (T (s.Db m (bas K.E l)))) := by
    intro T l u
    obtain ⟨L,d₁,e₁⟩ := M.curlJet_T' hM jQ ξ p (K.flat_vec p (bas K.E l)) u
    have d₂ : HasFDerivAt (fun x => T (ξ.val p x (bas K.E l)))
        (T.comp ((ContinuousLinearMap.apply ℝ E (bas K.E l)).comp (fderiv ℝ (ξ.val p) 0))) 0 :=
      T.hasFDerivAt.comp (0 : K.E)
        ((ContinuousLinearMap.apply ℝ E (bas K.E l)).hasFDerivAt.comp (0 : K.E) dξ)
    refine ⟨_,(dH.clm_apply d₁).inner ℝ d₂,fun m => ?_⟩
    change ⟪op (M.H (K.c p 0)) (tor j (M.conn.val p) (ξ.val p) 0 (re (K.a p 0) (bas K.E l)) u),
        T (fderiv ℝ (ξ.val p) 0 m (bas K.E l))⟫+
      ⟪op (M.H (K.c p 0)) (L m)+op (fderiv ℝ (M.chart p) 0 m) (tor j (M.conn.val p) (ξ.val p) 0
        (re (K.a p 0) (bas K.E l)) u),T (ξ.val p 0 (bas K.E l))⟫ = _
    rw [cp,e₁,a0,M.op_deriv,← M.curlJet_T hM jQ ξ p,← hs,s.T_skew (bas K.E l) u,
      s.T'_skew m (bas K.E l) u]
    change ⟪op (M.H p) (-s.T u (bas K.E l)),T (s.Db m (bas K.E l))⟫+
      ⟪op (M.H p) (-s.T' m u (bas K.E l))+op (M.H p) (s.Q m (-s.T u (bas K.E l))),
        T (s.b (bas K.E l))⟫ = -(⟪op (M.H p) (s.T' m u (bas K.E l)+s.Q m (s.T u (bas K.E l))),
          T (s.b (bas K.E l))⟫+⟪op (M.H p) (s.T u (bas K.E l)),T (s.Db m (bas K.E l))⟫)
    simp only [map_add,map_neg,inner_add_left,inner_neg_left]
    ring
  choose L₁ d₁ e₁ using half (ContinuousLinearMap.id ℝ E)
  choose L₂ d₂ e₂ using half j
  have sum : ∀ u, HasFDerivAt (fun x => M.torForm j ξ p x u)
      (∑ l, (L₁ l (turn K.E u)-L₂ l u)) 0 := fun u => by
    change HasFDerivAt (fun x => ∑ l, (⟪op (M.H (K.c p x)) (tor j (M.conn.val p) (ξ.val p) x
      (re (K.a p x) (bas K.E l)) (turn K.E u)),ξ.val p x (bas K.E l)⟫-⟪op (M.H (K.c p x))
        (tor j (M.conn.val p) (ξ.val p) x (re (K.a p x) (bas K.E l)) u),
          j (ξ.val p x (bas K.E l))⟫)) _ 0
    exact HasFDerivAt.fun_sum fun l _ => (d₁ l (turn K.E u)).fun_sub (d₂ l u)
  refine (OneForm.of_div fun k => sum (bas K.E k)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_apply,e₁,e₂]
  change -(M.bil p _ (s.b (bas K.E l))+M.bil p _ (s.Db (bas K.E k) (bas K.E l)))-
    -(M.bil p _ (s.j (s.b (bas K.E l)))+M.bil p _ (s.j (s.Db (bas K.E k) (bas K.E l)))) = _
  ring
end Square

/-- A form whose part of type (1,0) of the derivative is closed can be corrected
by an exact form. -/
theorem Metric.exists_correct [Nonempty X] (hM : M.Flat) (jj : ∀ a, j (j a) = -a)
    (jQ : ∀ p x u a, j (M.conn.val p x u a) = M.conn.val p x u (j a))
    (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) (ζ : K.Field fun g => P.ρ g)
    (cl : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), Shut (dol₁ j (bar j (M.conn.val p)) (ζ.val p)) x) :
    ∃ v : X → E, K.Smooth v ∧ (∀ g p, v (g • p) = P.ρ g (v p)) ∧
      ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ a b,
        dol₁ j (bar j (M.conn.val p)) (fun y => ζ.val p y-K.slope v p y) x a b = 0 := by
  obtain ⟨v,sv,ev,bv⟩ := M.exists_box hM (M.rest_smooth jρ ζ) (M.rest_equiv jρ ζ) fun a ha =>
    ⟨M.pairOne ζ jρ ha,M.pairOne_div hM jQ ζ jρ ha⟩
  have hv := Affine.of_equiv sv ev
  let ξ : K.Field fun g => P.ρ g := ζ.sub hv.d
  have h0 := fun p => centre_mem (K := K) p
  -- the trace of the curl vanishes
  have r0 : ∀ p, M.rest j ξ p = 0 := fun p => by
    have e : ∀ k, tor j (M.conn.val p) (ξ.val p) 0 (bas K.E k) (turn K.E (bas K.E k)) =
        tor j (M.conn.val p) (ζ.val p) 0 (bas K.E k) (turn K.E (bas K.E k))-
          tor j (M.conn.val p) (hv.d.val p) 0 (bas K.E k) (turn K.E (bas K.E k)) := fun k =>
      tor_sub (ζ.diff p (h0 p)) (hv.d.diff p (h0 p)) _ _
    have := M.rest_d hM jQ hv p
    rw [Metric.rest] at this ⊢
    simp_rw [e]
    rw [Finset.sum_sub_distrib,smul_sub,this,bv]
    exact sub_self _
  -- the curl is closed
  have sθ : ∀ p, ContDiffOn ℝ ∞ (bar j (M.conn.val p)) (ball 0 (K.r p)) := fun p =>
    bar_smooth (M.conn.smooth p)
  have cξ : ∀ p, Shut (dol₁ j (bar j (M.conn.val p)) (ξ.val p)) 0 := fun p => by
    refine Shut.congr isOpen_ball (fun y hy a b => (dol₁_sub isOpen_ball hy (ζ.smooth p)
      (hv.d.smooth p) a b).symm) (h0 p) (Shut.sub
        (dol₁_diff isOpen_ball (sθ p) (ζ.smooth p) (h0 p))
        (dol₁_diff isOpen_ball (sθ p) (hv.d.smooth p) (h0 p)) (cl p 0 (h0 p)) ?_)
    exact shut_d isOpen_ball (sθ p) (sv p) (fun x hx a b => M.bar_closed hM p hx a b) (h0 p)
  have T'e : ∀ p u a b, (M.curlJet hM jQ ξ p).T' u a b = (2 : ℝ) • j (fderiv ℝ
      (fun y => dol₁ j (bar j (M.conn.val p)) (ξ.val p) y a b) 0 u) := fun p u a b => by
    obtain ⟨L,dL,eL⟩ := M.curlJet_T' hM jQ ξ p (hasFDerivAt_const a (0 : K.E)) b
    have d := (dol₁_diff (j := j) isOpen_ball (sθ p) (ξ.smooth p) (h0 p) a b).hasFDerivAt
    have d' := (j.hasFDerivAt.comp (0 : K.E) d).fun_const_smul (2 : ℝ)
    have e : (fun y => tor j (M.conn.val p) (ξ.val p) y a b) = fun y => (2 : ℝ) • (⇑j ∘ fun y =>
        dol₁ j (bar j (M.conn.val p)) (ξ.val p) y a b) y := funext fun y => tor_dol jj a b
    rw [e] at dL
    rw [← eL,dL.unique d']; rfl
  have cj : ∀ p u a b, (M.curlJet hM jQ ξ p).T' u a b+(M.curlJet hM jQ ξ p).T' a b u+
      (M.curlJet hM jQ ξ p).T' b u a = 0 := fun p u a b => by
    rw [T'e,T'e,T'e,← smul_add,← smul_add,← map_add,← map_add,cξ p u a b,map_zero,smul_zero]
  have tr : ∀ p, ∑ k, (M.curlJet hM jQ ξ p).T (bas K.E k) (turn K.E (bas K.E k)) = 0 := fun p =>
    (smul_eq_zero.mp (r0 p)).resolve_left (by norm_num)
  have tr' : ∀ p m, ∑ k, (M.curlJet hM jQ ξ p).T' m (bas K.E k) (turn K.E (bas K.E k)) = 0 :=
    fun p m => by
      choose L dL eL using fun k => M.curlJet_T' hM jQ ξ p (K.flat_vec p (bas K.E k))
        (turn K.E (bas K.E k))
      have d := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => dL k
      have e : (fun y => ∑ k, tor j (M.conn.val p) (ξ.val p) y (re (K.a p y) (bas K.E k))
          (turn K.E (bas K.E k))) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (h0 p)] with y hy
        have := M.rest_at jρ ξ p hy
        rw [r0] at this
        exact (smul_eq_zero.mp this.symm).resolve_left (by norm_num)
      have u := congrArg (fun T : K.E →L[ℝ] E => T m)
        (d.unique ((hasFDerivAt_const (0 : E) (0 : K.E)).congr_of_eventuallyEq e))
      beta_reduce at u
      rw [_root_.sum_apply,Finset.sum_congr rfl fun k _ => eL k m] at u
      have a0 : ∀ v : K.E, re (K.a p 0) v = v := fun v => by rw [K.one]; rfl
      simp_rw [a0] at u
      exact u
  -- the square of the curl is a divergence
  have id : ∀ p, (M.torOne j ξ jρ).div p = (1/2 : ℝ)*∑ k, ∑ l,
      M.bil p ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l))
        ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l)) := fun p => by
    rw [M.torOne_div ξ hM jQ jρ]
    exact (M.curlJet hM jQ ξ p).square (cj p) (tr p) (tr' p) (M.bil p)
      fun u a b => M.sa_centre p u a b
  have nn : ∀ p k l, 0 ≤ M.bil p ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l))
      ((M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l)) := fun p k l => Pos.nonneg (M.pos p) _
  have zero : ∀ p a b, tor j (M.conn.val p) (ξ.val p) 0 a b = 0 := fun p a b => by
    have z := (M.torOne j ξ jρ).vanish (fun p => by
      rw [id]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        nn p k l)) p
    rw [id] at z
    have z' := (mul_eq_zero.mp z).resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn p k l] at z'
    have each : ∀ k l, (M.curlJet hM jQ ξ p).T (bas K.E k) (bas K.E l) = 0 := fun k l => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => nn p k l).mp (z' k (Finset.mem_univ k)) l
        (Finset.mem_univ l)
      by_contra nz
      exact (M.pos p _ nz).ne' this
    let B : K.E →ₗ[ℝ] K.E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (M.curlJet hM jQ ξ p).T
      (fun a a' b => (M.curlJet hM jQ ξ p).T_add a a' b)
      (fun r a b => (M.curlJet hM jQ ξ p).T_smul r a b)
      (fun a b b' => (M.curlJet hM jQ ξ p).T_add' a b b')
      fun r a b => (M.curlJet hM jQ ξ p).T_smul' r a b
    have all : B = 0 := by
      refine (bas K.E).toBasis.ext fun k => (bas K.E).toBasis.ext fun l => ?_
      rw [OrthonormalBasis.coe_toBasis]
      exact each k l
    exact congrArg (fun T : K.E →ₗ[ℝ] K.E →ₗ[ℝ] E => T a b) all
  exact ⟨v,sv,ev,fun p x hx a b => dol_of_tor jj (M.tor_zero jρ ξ zero p hx a b)⟩
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
