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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Hol

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {x : E} {f : E → F} {u : Set E} {g : F → G} {a b : E → ℂ}
open Complex
open scoped Real

def along (f : E → F) (v : E) (p : E × ℂ) := (p.2 ^ 2)⁻¹ • f (p.1 + p.2 • v)

theorem along_hol {y : E} {z : ℂ} {v : E} (h : Hol f (y+z • v)) (k : z ≠ 0) :
    Hol (along f v) (y,z) := by
  have e : Hol (fun p : E × ℂ => p.1 + p.2 • v) (y,z) := Hol.fst.add (Hol.snd.smul (Hol.const _))
  exact ((Hol.snd.pow 2).inv (pow_ne_zero _ k)).smul (h.comp_of_eq e rfl)

theorem line_value (v : E) (d : DifferentiableAt ℂ f x) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f x v) 0 := by
  have h : HasDerivAt (fun z : ℂ => x+z • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)
  have k : HasFDerivAt f (fderiv ℂ f x) (x+(0:ℂ) • v) := by
    rw [zero_smul,add_zero]; exact d.hasFDerivAt
  exact k.comp_hasDerivAt _ h

theorem tube_line (h : Hol f x) (v : E) :
    ∃ R > 0, ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) R, Hol f (y+z • v) := by
  have k : Tendsto (fun p : E × ℂ => p.1+p.2 • v) (𝓝 (x,0)) (𝓝 x) := by
    simpa using (show Continuous fun p : E × ℂ => p.1+p.2 • v by fun_prop).tendsto (x,0)
  obtain ⟨U,u,V,b,e⟩ := mem_nhds_prod_iff.mp (k.eventually h.near)
  obtain ⟨r,a,w⟩ := Metric.mem_nhds_iff.mp b
  exact ⟨r/2,half_pos a,mem_of_superset u fun y m z t =>
    @e (y,z) ⟨m,w (closedBall_subset_ball (half_lt_self a) t)⟩⟩

variable [CompleteSpace F]

theorem line_formula {R : ℝ} (k : 0 < R) {v : E} (h : ∀ z ∈ closedBall (0:ℂ) R, Hol f (x+z • v)) :
    fderiv ℂ f x v = (2 * π * I : ℂ)⁻¹ • ∮ w in C(0,R), along f v (x,w) := by
  let W := {z : ℂ | Hol f (x+z • v)}
  have o : IsOpen W := (Hol.openSet f).preimage (by fun_prop : Continuous fun z : ℂ => x+z • v)
  have d : DifferentiableOn ℂ (fun z : ℂ => f (x+z • v)) W :=
    fun y e => (Hol.diff e).comp_differentiableWithinAt y (by fun_prop)
  have t := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable o h d
    (mem_ball_self k)
  have m := (h 0 (mem_closedBall_self k.le)).diff
  rw [zero_smul,add_zero] at m
  rw [(line_value v m).deriv] at t
  simpa only [along,sub_zero] using t.symm

theorem Hol.direction_cont (h : Hol f x) (v : E) : ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R,b,k⟩ := tube_line h v
  have t := circ_cont (x := x) (f := along f v) (c := 0) b.le fun w m =>
    (along_hol (k.self_of_nhds w (sphere_subset_closedBall m))
      (sphere_disjoint_ball.ne_of_mem m (mem_ball_self b))).near.mono fun _ a => a.cont
  exact (t.const_smul ((2 * π * I : ℂ)⁻¹)).congr
    (k.mono fun y a => (line_formula b a).symm)

variable [FiniteDimensional ℂ E]

theorem Hol.derivative_cont (h : Hol f x) : ContinuousAt (fderiv ℂ f) x :=
  continuousAt_clm_apply.mpr (h.direction_cont)

theorem Hol.smooth_one (h : Hol f x) : ContDiffAt ℂ 1 f x := by
  let V := {y | Hol f y}
  have o := Hol.openSet f
  have k : ContDiffOn ℂ 1 f V := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen o]
    exact ⟨fun _ a => (Hol.diff a).differentiableWithinAt,by simp,
      contDiffOn_zero.mpr fun _ a => (Hol.derivative_cont a).continuousWithinAt⟩
  exact k.contDiffAt (o.mem_nhds h)

theorem Hol.strict (h : Hol f x) : HasStrictFDerivAt f (fderiv ℂ f x) x :=
  h.smooth_one.hasStrictFDerivAt h.diff.hasFDerivAt one_ne_zero

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
