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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Integrate
public import Mathlib.Analysis.Analytic.Order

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
namespace Hol

theorem pi {ι : Type} [Fintype ι] {h : E → ι → F} (k : ∀ i, Hol (fun x => h x i) x) : Hol h x :=
  (eventually_all.mpr k).mono fun _ e => differentiableAt_pi.mpr e

theorem of_apply [FiniteDimensional ℂ F] {h : E → F →L[ℂ] G}
    (a : ∀ v, Hol (fun y => h y v) x) : Hol h x := by
  let e : (F →L[ℂ] G) ≃L[ℂ] Fin (finrank ℂ F) → G :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm).arrowCongr
      (1 : G ≃L[ℂ] G)).trans (ContinuousLinearEquiv.piRing _)
  have m : Hol (e ∘ h) x := pi (h := e ∘ h) fun i => a _
  have t := (clm (x := e (h x)) e.symm.toContinuousLinearMap).comp (f := e ∘ h) (x := x) m
  exact t.congr (.of_forall fun _ => e.symm_apply_apply _)

theorem deriv [FiniteDimensional ℂ E] [CompleteSpace F] (h : Hol f x) :
    Hol (fderiv ℂ f) x := of_apply (fun v => h.dir v)

theorem analytic [CompleteSpace F] {f : ℂ → F} {z : ℂ} (h : Hol f z) : AnalyticAt ℂ f z :=
  DifferentiableOn.analyticAt (s := {w | Hol f w}) (fun _ t => (Hol.diff t).differentiableWithinAt)
    ((openSet f).mem_nhds h)

theorem of_analytic [CompleteSpace F] {f : ℂ → F} {z : ℂ} (h : AnalyticAt ℂ f z) : Hol f z :=
  h.eventually_analyticAt.mono fun _ k => k.differentiableAt

theorem separate {H : E → F → G} {y : F} (k : Hol H.uncurry (x,y)) :
    Hol (H x) y :=
  k.comp_of_eq ((const x).prod (id y)) rfl

theorem ident [CompleteSpace F] (k : Convex ℝ u) (s : ∀ y ∈ u, Hol f y)
    {z : E} (a : z ∈ u) (b : x ∈ u) (e : ∀ᶠ y in 𝓝 z, f y = 0) : f x = 0 := by
  let l (w : ℂ) := z + w • (x-z)
  have d (t : ℂ) : Hol l t := (const _).add ((id _).smul (const _))
  have m : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' u) := fun y h => ((s _ h).comp (f := l) (x := y) (d y)).analytic
  have q : Convex ℝ (l ⁻¹' u) := by
    intro i hi j hj r t hr ht w
    have p := k (show l i ∈ u from hi) (show l j ∈ u from hj) hr ht w
    rw [show r • l i + t • l j = l (r • i+t • j) by
      simp only [l,smul_add,add_smul,smul_assoc,add_add_add_comm]
      rw [← add_smul,w,one_smul]] at p
    exact p
  have z0 : l 0 = z := by simp [l]
  have l1 : l 1 = x := by simp [l]
  have c := (d 0).cont.tendsto
  rw [z0] at c
  have y : EqOn (f ∘ l) 0 (l ⁻¹' u) :=
    m.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) q.isPreconnected
      (show (0:ℂ) ∈ l ⁻¹' u by rwa [mem_preimage,z0]) (c.eventually e)
  exact (congrArg f l1.symm).trans (y (show (1:ℂ) ∈ l ⁻¹' u by rwa [mem_preimage,l1]))

end Hol
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
