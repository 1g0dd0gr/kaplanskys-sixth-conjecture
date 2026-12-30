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
public import LeanK6.SphereIntegrality.ComplexAnalysis.HolCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination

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
open Complex
open scoped Real
variable {c z w : ℂ} {R : ℝ} {f b : ℂ → ℂ}

def zeros (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : Finset ℂ := open Classical in
  if h : {z ∈ closedBall c R | f z = 0}.Finite then h.toFinset else ∅

structure Disc (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  hol : ∀ w ∈ closedBall c R, Hol f w
  boundary : ∀ w ∈ sphere c R, f w ≠ 0

theorem finite_zeros {s : Set ℂ} (k : IsCompact s) (l : IsPreconnected s)
    (h : ∀ z ∈ s, Hol f z) {z : ℂ} (u : z ∈ s) (e : f z ≠ 0) : {y ∈ s | f y = 0}.Finite := by
  have a : AnalyticOnNhd ℂ f s := fun y m => (h y m).analytic
  have t := a.eqOn_zero_or_eventually_ne_zero_of_preconnected l
  have r := k.finite_sdiff_of_mem_codiscreteWithin (t.resolve_left fun q => e (q u))
  exact r.subset fun _ q => ⟨q.1,fun no => no q.2⟩

namespace Disc

variable (h : Disc f c R)
include h

theorem witness : ∃ w ∈ closedBall c R, f w ≠ 0 := by
  have k : c+(R:ℂ) ∈ sphere c R := by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_of_nonneg h.pos.le]
  exact ⟨_,sphere_subset_closedBall k,h.boundary _ k⟩

theorem finite : {w ∈ closedBall c R | f w = 0}.Finite := by
  obtain ⟨w,k,r⟩ := h.witness
  exact finite_zeros (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected h.hol k r

theorem mem : z ∈ zeros f c R ↔ z ∈ closedBall c R ∧ f z = 0 := by
  rw [zeros,dite_eq_left h.finite,Set.Finite.mem_toFinset];rfl

theorem interior (m : z ∈ zeros f c R) : z ∈ ball c R :=
  (mem_closedBall.mp (h.mem.mp m).1).lt_of_ne fun e => h.boundary _ (mem_sphere.mpr e) (h.mem.mp m).2

theorem order (m : z ∈ closedBall c R) : analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w,k,r⟩ := h.witness
  exact fun e => r (Hol.ident (convex_closedBall _ _) h.hol m k (analyticOrderAt_eq_top.mp e))

theorem mult_pos (m : z ∈ zeros f c R) : 0 < analyticOrderNatAt f z := by
  obtain ⟨l,e⟩ := h.mem.mp m
  have a := ((h.hol z l).analytic.analyticOrderAt_ne_zero).mpr e
  rw [← Nat.cast_analyticOrderNatAt (h.order l)] at a
  exact Nat.pos_of_ne_zero fun t => a (by rw [t,Nat.cast_zero])

end Disc

theorem log_split (h : AnalyticAt ℂ f z) (a : analyticOrderAt f z ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ y in 𝓝[≠] z, deriv f y / f y = (analyticOrderNatAt f z : ℂ) / (y-z) + g y := by
  obtain ⟨k,r,b,e⟩ := h.analyticOrderAt_ne_top.mp a
  refine ⟨fun y => deriv k y/k y,r.deriv.div r b,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds r.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (r.continuousAt.eventually_ne b)] with y u eq t p
  have l : y-z ≠ 0 := sub_ne_zero.mpr u
  let n := analyticOrderNatAt f z
  have m := ((((hasDerivAt_id' y).sub_const z).pow n).mul t.differentiableAt.hasDerivAt)
  have eq' : f =ᶠ[𝓝 y] ((fun x => x-z)^n) * k := eq
  rw [eq'.deriv_eq,m.deriv,eq'.eq_of_nhds]
  change ((n:ℂ) * (y-z)^(n-1)*1*k y + (y-z)^n * deriv k y) / ((y-z)^n*k y) =
    (n:ℂ)/(y-z) + deriv k y/k y
  by_cases q : n = 0
  · simp [q]
  have o : n-1+1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero q)
  have d : (y-z)^(n-1)*(y-z) = (y-z)^n := by rw [← pow_succ,o]
  field_simp
  linear_combination (n:ℂ) * k y * d

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
