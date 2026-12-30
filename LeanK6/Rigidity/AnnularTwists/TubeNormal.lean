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

public import LeanK6.Rigidity.AnnularTwists.TubeLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

structure Curve (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ (2 * Real.pi)
  regular : ∀ t, deriv γ t ≠ 0
  simple : ∀ t u, γ t = γ u → Circle.exp t = Circle.exp u

def normal (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  γ p.1 + p.2 • (-Complex.I * deriv γ p.1)

theorem normal_zero (γ : ℝ → ℂ) (t : ℝ) : normal γ (t,0) = γ t := by simp [normal]

namespace Curve

variable {γ : ℝ → ℂ} (h : Curve γ)
include h

theorem smooth_normal : ContDiff ℝ ∞ (normal γ) := by
  have d : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp h.smooth).2
  exact (h.smooth.comp contDiff_fst).add
    (contDiff_snd.smul (contDiff_const.mul (d.comp contDiff_fst)))

theorem normal_eq {t u : ℝ} (he : Circle.exp t = Circle.exp u) (r : ℝ) :
    normal γ (t,r) = normal γ (u,r) := by
  obtain ⟨m,rfl⟩ := Circle.exp_eq_exp.mp he
  let k := (m : ℝ) * (2 * Real.pi)
  have p : Function.Periodic γ k := by simpa [zsmul_eq_mul] using h.periodic.zsmul m
  have d : deriv γ (u+k) = deriv γ u := by
    rw [← deriv_comp_add_const γ k u,show (fun t => γ (t+k)) = γ from funext p]
  change γ (u+k) + r • (-Complex.I * deriv γ (u+k)) = _
  rw [p u,d]
  rfl

theorem regular_core (t : ℝ) : RegularAt (normal γ) (t,0) := by
  apply by_columns h.smooth_normal (h.regular t) one_ne_zero one_ne_zero
  · simpa only [normal_zero,one_smul] using (h.smooth.differentiable (by simp) t).hasDerivAt
  · simpa only [normal,one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (-Complex.I * deriv γ t)).const_add (γ t))

def Separated (γ : ℝ → ℂ) (tu rs : ℝ × ℝ) : Prop :=
  normal γ (tu.1,rs.1) = normal γ (tu.2,rs.2) →
    Circle.exp tu.1 = Circle.exp tu.2 ∧ rs.1 = rs.2

theorem separate (t u : ℝ) :
    ∀ᶠ q in 𝓝 ((t,u),(0 : ℝ × ℝ)), Separated γ q.1 q.2 := by
  have a : Tendsto (fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.1,q.2.1))
      (𝓝 ((t,u),(0 : ℝ × ℝ))) (𝓝 (t,0)) :=
    (continuous_fst.fst.prodMk continuous_snd.fst).continuousAt
  by_cases e : γ t = γ u
  · obtain ⟨g,_,l,_⟩ := (h.regular_core t).inverse product_rank
    have b : Tendsto (fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2-u+t,q.2.2))
        (𝓝 ((t,u),(0 : ℝ × ℝ))) (𝓝 (t,0)) := by
      have bc : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2-u+t,q.2.2) := by fun_prop
      simpa only [sub_self,zero_add,Prod.snd_zero] using
        (bc.tendsto ((t,u),(0 : ℝ × ℝ)))
    filter_upwards [a.eventually l,b.eventually l] with q hq hk
    intro eq
    have c : Circle.exp (q.1.2-u+t) = Circle.exp q.1.2 := by
      rw [Circle.exp_add,h.simple t u e,← Circle.exp_add,sub_add_cancel]
    have w := hq.symm.trans ((congrArg g (eq.trans (h.normal_eq c q.2.2).symm)).trans hk)
    exact ⟨(congrArg Circle.exp (congrArg Prod.fst w)).trans c,congrArg Prod.snd w⟩
  have b : Tendsto (fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2,q.2.2))
      (𝓝 ((t,u),(0 : ℝ × ℝ))) (𝓝 (u,0)) :=
    (continuous_fst.snd.prodMk continuous_snd.snd).continuousAt
  have c := (h.smooth_normal.continuous.tendsto _).comp a
  have d := (h.smooth_normal.continuous.tendsto _).comp b
  have ne : normal γ (t,0) ≠ normal γ (u,0) := by simpa only [normal_zero] using e
  filter_upwards [(c.sub d).eventually_ne (sub_ne_zero.mpr ne)] with _ hq
  exact fun eq => (hq (sub_eq_zero.mpr eq)).elim

end Curve

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
