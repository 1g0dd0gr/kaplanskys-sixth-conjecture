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

public import LeanK6.LinkInvariants.SmoothApproximation.Pole
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Module Metric
open scoped RealInnerProductSpace ContDiff

structure Stereo where
  pole : E4
  unit : ‖pole‖ = 1
  coords : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E3

namespace Stereo

def atPole (p : E4) (hp : ‖p‖ = 1) : Stereo := by
  letI : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₀ : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  exact ⟨p, hp, (OrthonormalBasis.fromOrthogonalSpanSingleton 3 h₀).repr⟩

def forward (S : Stereo) (x : E4) : E3 := S.coords (stereoToFun S.pole x)

def back (S : Stereo) (z : E3) : E4 :=
  stereoInvFunAux S.pole (S.coords.symm z : E4)

def push (S : Stereo) (x : E4) : E4 →L[ℝ] E3 := fderiv ℝ S.forward x

def pull (S : Stereo) (z : E3) : E3 →L[ℝ] E4 := fderiv ℝ S.back z

variable (S : Stereo) {x w : E4} {m : ℕ∞ω}

theorem unit_back (z : E3) : ‖S.back z‖ = 1 :=
  norm_eq_of_mem_sphere (stereoInvFun S.unit (S.coords.symm z))

theorem back_ne_pole (z : E3) : S.back z ≠ S.pole := by
  intro he
  exact stereoInvFun_ne_north_pole S.unit (S.coords.symm z) (Subtype.ext he)

theorem back_forward (hx : ‖x‖ = 1) (hp : x ≠ S.pole) : S.back (S.forward x) = x := by
  unfold back forward
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact congrArg Subtype.val
    (stereo_left_inv S.unit (x := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩) hp)

@[simp] theorem forward_back (z : E3) : S.forward (S.back z) = z := by
  change S.coords (stereoToFun S.pole (stereoInvFun S.unit (S.coords.symm z))) = z
  rw [stereo_right_inv, LinearIsometryEquiv.apply_symm_apply]

theorem injective_back : Injective S.back := LeftInverse.injective S.forward_back

theorem smooth_back : ContDiff ℝ m S.back :=
  contDiff_stereoInvFunAux.comp
    ((ℝ ∙ S.pole)ᗮ.subtypeL.contDiff.comp S.coords.symm.contDiff)

theorem smooth_forward (hx : ‖x‖ = 1) (hp : x ≠ S.pole) : ContDiffAt ℝ m S.forward x := by
  have he : innerSL ℝ S.pole x ≠ 1 :=
    ((inner_lt_one_iff_real_of_norm_eq_one S.unit hx).mpr hp.symm).ne
  have hs : ContDiffAt ℝ m (stereoToFun S.pole) x :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne_fun (innerSL ℝ S.pole).continuous continuous_const).mem_nhds he)
  exact S.coords.contDiff.contDiffAt.comp _ hs

theorem smooth_push (hx : ‖x‖ = 1) (hp : x ≠ S.pole) : ContDiffAt ℝ m S.push x :=
  (S.smooth_forward (m := m + 1) hx hp).fderiv_right le_rfl

theorem hasFDerivAt_forward (hx : ‖x‖ = 1) (hp : x ≠ S.pole) :
    HasFDerivAt S.forward (S.push x) x :=
  ((S.smooth_forward (m := 1) hx hp).differentiableAt one_ne_zero).hasFDerivAt

theorem hasFDerivAt_back (z : E3) : HasFDerivAt S.back (S.pull z) z :=
  ((S.smooth_back (m := 1)).differentiable one_ne_zero z).hasFDerivAt

theorem tangent_arc (hx : ‖x‖ = 1) (hw : ⟪x, w⟫ = 0) :
    ∃ γ : ℝ → E4, γ 0 = x ∧ HasDerivAt γ w 0 ∧ ∀ t, ‖γ t‖ = 1 := by
  let c : ℝ → E4 := fun t => t • w
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hc₀ : c 0 = 0 := zero_smul ℝ w
  refine ⟨stereoInvFunAux (-x) ∘ c, ?_, ?_, ?_⟩
  · rw [comp_apply, hc₀, stereoInvFunAux_apply, norm_zero]
    norm_num
    module
  · have hd := hasFDerivAt_stereoInvFunAux (-x)
    rw [← hc₀] at hd
    exact hd.comp_hasDerivAt 0 hc
  · intro t
    apply mem_sphere_zero_iff_norm.mp
    apply stereoInvFunAux_mem (show ‖-x‖ = 1 by rw [norm_neg, hx])
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [c, inner_neg_left, inner_smul_right, hw, mul_zero, neg_zero]

theorem pull_push (hx : ‖x‖ = 1) (hp : x ≠ S.pole) (hw : ⟪x, w⟫ = 0) :
    S.pull (S.forward x) (S.push x w) = w := by
  obtain ⟨γ, h₀, hd, hγ⟩ := tangent_arc hx hw
  have hfor := S.hasFDerivAt_forward (hγ 0) (h₀.trans_ne hp)
  have hb := (S.hasFDerivAt_back (S.forward (γ 0))).comp_hasDerivAt 0
    (hfor.comp_hasDerivAt 0 hd)
  have he : γ =ᶠ[𝓝 0] S.back ∘ S.forward ∘ γ := by
    filter_upwards [hd.continuousAt.eventually_ne (h₀.trans_ne hp)] with t ht
    exact (S.back_forward (hγ t) ht).symm
  have h := (hb.congr_of_eventuallyEq he).unique hd
  rwa [h₀] at h

theorem push_ne_zero (hx : ‖x‖ = 1) (hp : x ≠ S.pole) (hw : ⟪x, w⟫ = 0)
    (hne : w ≠ 0) : S.push x w ≠ 0 := by
  intro he
  apply hne
  rw [← S.pull_push hx hp hw, he, map_zero]

theorem push_transverse {d : E4} (hx : ‖x‖ = 1) (hp : x ≠ S.pole)
    (hd : ⟪x, d⟫ = 0) (hw : ⟪x, w⟫ = 0) (hi : LinearIndependent ℝ ![d, w]) :
    LinearIndependent ℝ ![S.push x d, S.push x w] := by
  refine linearIndependent_fin2.mpr ⟨S.push_ne_zero hx hp hw (hi.ne_zero 1), ?_⟩
  intro a he
  change a • S.push x w = S.push x d at he
  have he' := congrArg (S.pull (S.forward x)) he
  rw [map_smul, S.pull_push hx hp hw, S.pull_push hx hp hd] at he'
  exact (linearIndependent_fin2.mp hi).2 a he'

def flip : Stereo := ⟨S.pole, S.unit, S.coords.trans (LinearIsometryEquiv.neg ℝ)⟩

@[simp] theorem forward_flip (x : E4) : S.flip.forward x = -S.forward x := rfl

theorem push_flip (hx : ‖x‖ = 1) (hp : x ≠ S.pole) :
    S.flip.push x = -S.push x :=
  (S.hasFDerivAt_forward hx hp).neg.fderiv

theorem flip_det :
    LinearMap.det (LinearIsometryEquiv.neg ℝ (E := E3)).toLinearEquiv.toLinearMap = -1 := by
  have he : (LinearIsometryEquiv.neg ℝ (E := E3)).toLinearEquiv.toLinearMap =
      (-1 : ℝ) • (LinearMap.id : E3 →ₗ[ℝ] E3) := by
    apply LinearMap.ext
    intro z
    change -z = (-1 : ℝ) • z
    rw [neg_one_smul]
  rw [he, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

end Stereo

end LeanK6.Divisibility.LinkApprox
