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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Directional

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
open Complex MeasureTheory
open scoped Real

theorem partial_left {f : E × G → F} {y : G} (h : DifferentiableAt ℂ f (x,y)) :
    HasFDerivAt (fun u => f (u,y))
      ((fderiv ℂ f (x,y)).comp (ContinuousLinearMap.inl ℂ E G)) x := by
  have k : HasFDerivAt (fun u => (u,y)) (ContinuousLinearMap.inl ℂ E G) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact h.hasFDerivAt.comp x k

theorem partial_right {f : E × G → F} {y : G} (h : DifferentiableAt ℂ f (x,y)) :
    HasFDerivAt (fun u => f (x,u))
      ((fderiv ℂ f (x,y)).comp (ContinuousLinearMap.inr ℂ E G)) y := by
  have k : HasFDerivAt (fun u => (x,u)) (ContinuousLinearMap.inr ℂ E G) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact h.hasFDerivAt.comp y k

variable [FiniteDimensional ℂ E] [CompleteSpace F]

theorem param_diff {f : E × ℂ → F} {γ b : ℝ → ℂ} (a : Continuous γ) (s : Continuous b)
    {K : Set ℝ} (c : IsCompact K)
    (h : ∀ z ∈ K, Hol f (x,γ z)) :
    DifferentiableAt ℂ (fun y => ∫ z in K, b z • f (y,γ z)) x := by
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  let q (p : E × ℝ) := (p.1,γ p.2)
  have qc : Continuous q := by unfold q; fun_prop
  have w := c.eventually_forall_of_forall_eventually (x₀ := x) (P := fun y z => Hol f (y,γ z))
    (fun z e => (qc.tendsto (x,z)).eventually (h z e).near)
  let U := {y | ∀ z ∈ K, Hol f (y,γ z)}
  have t : U ∈ 𝓝 x := w
  let L (p : E × ℝ) := (fderiv ℂ f (q p)).comp (ContinuousLinearMap.inl ℂ E ℂ)
  have l : ∀ p ∈ U ×ˢ K, ContinuousAt L p :=
    fun p e => (((e.1 p.2 e.2).derivative_cont.comp (f := q) (x := p) qc.continuousAt).clm_comp continuousAt_const)
  let H := fun y z => b z • f (y,γ z)
  have m (p : E × ℝ) (e : p ∈ U ×ˢ K) : HasFDerivAt (fun y => H y p.2) (b p.2 • L p) p.1 :=
    (partial_left (e.1 p.2 e.2).diff).const_smul (b p.2)
  refine (hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
    (F := H) (𝕜 := ℂ) (μ := volume) t c c.measure_lt_top.ne (Set.Subset.refl K) ?_ ?_ ?_).differentiableAt
  · intro p e
    exact (((s.comp continuous_snd).continuousAt).smul
      ((e.1 p.2 e.2).cont.comp (f := q) (x := p) qc.continuousAt)).continuousWithinAt
  · exact fun z hz y hy => (m (y,z) ⟨hy,hz⟩).differentiableAt.differentiableWithinAt
  · have r : ContinuousOn (fun p : E × ℝ => b p.2 • L p) (U ×ˢ K) :=
      fun p e => (((s.comp continuous_snd).continuousAt).smul (l p e)).continuousWithinAt
    exact r.congr fun p e => (m p e).fderiv

theorem circle_diff {f : E × ℂ → F} {c : ℂ} {R : ℝ} (a : 0 ≤ R)
    (h : ∀ z ∈ sphere c R, Hol f (x,z)) :
    DifferentiableAt ℂ (fun y => ∮ w in C(c,R), f (y,w)) x := by
  simp only [circleIntegral_def_Icc,deriv_circleMap]
  exact param_diff (continuous_circleMap c R) ((continuous_circleMap 0 R).mul continuous_const)
    isCompact_Icc (fun z _ => h _ (circleMap_mem_sphere c a z))

theorem circle_hol {f : E × ℂ → F} {c : ℂ} {R : ℝ} (a : 0 ≤ R)
    (h : ∀ z ∈ sphere c R, Hol f (x,z)) :
    Hol (fun y => ∮ w in C(c,R), f (y,w)) x :=
  ((isCompact_sphere c R).eventually_forall_of_forall_eventually
    (x₀ := x) (P := fun y z => Hol f (y,z)) (fun z hz => (h z hz).near)).mono fun _ k => circle_diff a k

theorem Hol.dir (h : Hol f x) (v : E) : Hol (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R,b,k⟩ := tube_line h v
  have t := circle_hol (x := x) (f := along f v) (c := 0) b.le fun w m =>
    along_hol (k.self_of_nhds w (sphere_subset_closedBall m))
      (sphere_disjoint_ball.ne_of_mem m (mem_ball_self b))
  exact ((Hol.const _).smul t).congr (k.mono fun y a => (line_formula b a).symm)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
