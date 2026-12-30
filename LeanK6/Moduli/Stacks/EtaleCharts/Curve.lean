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

public import LeanK6.Moduli.Stacks.EtaleCharts.Differential
public import LeanK6.Moduli.Stacks.EtaleCharts.Formal
public import LeanK6.Moduli.Stacks.StackMaps.Fiber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Affine
open Topology Filter Formal

variable {X Y : Affine} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {q : V → X.C} {p : V → Y.C} {v : V} {w : X.Pt (DualNumber ℂ)}

structure HasJet (q : V → X.C) (v : V) (w : X.Pt (DualNumber ℂ)) : Prop where
  diff : DifferentiableAt ℂ (fun z => (q z).val) 0
  start : push π w = q 0
  velocity : Affine.velocity w = fderiv ℂ (fun z => (q z).val) 0 v

namespace HasJet

theorem exists_of_diff (h : DifferentiableAt ℂ (fun z => (q z).val) 0) (v : V) :
    ∃ w, HasJet q v w := by
  have m : fderiv ℂ (fun z => (q z).val) 0 v ∈ X.tangent (q 0) := by
    intro j
    rw [← PolynomialData.derivative]
    have eq : PolynomialData.value (X.eqn j) ∘ (fun z => (q z).val) =
        Function.const V (0 : ℂ) := funext fun z => (q z).property j
    have t := fderiv_comp (𝕜 := ℂ) (f := fun z => (q z).val) 0
      (PolynomialData.diff (X.eqn j) _) h
    rw [eq,fderiv_const] at t
    exact DFunLike.congr_fun t.symm v
  exact ⟨jet _ m,h,rfl,rfl⟩

theorem unique {w' : X.Pt (DualNumber ℂ)} (h : HasJet q v w) (k : HasJet q v w') : w = w' := by
  apply Subtype.ext
  rw [← dual_velocity w,← dual_velocity w',h.velocity,k.velocity,h.start,k.start]

theorem regular (h : HasJet q v w) (f : Regular X Y) :
    HasJet (fun z => f.map (q z)) v (f.app w) where
  diff := (f.contDiff.differentiable (by simp) _).comp _ h.diff
  start := (f.push_app _ _).trans (congrArg f.map h.start)
  velocity := by
    have u := fderiv_comp (𝕜 := ℂ) (f := fun z => (q z).val) 0
      (f.contDiff.differentiable (by simp) _) h.diff
    rw [f.velocity_app,h.start,h.velocity,← f.derivative]
    exact DFunLike.congr_fun u.symm v

theorem congr {r : V → X.C} (h : HasJet q v w) (e : q =ᶠ[𝓝 0] r) : HasJet r v w := by
  have g : (fun z => (q z).val) =ᶠ[𝓝 0] (fun z => (r z).val) :=
    e.mono fun _ hz => congrArg Subtype.val hz
  exact ⟨h.diff.congr_of_eventuallyEq g.symm,h.start.trans e.eq_of_nhds,
    h.velocity.trans (DFunLike.congr_fun g.fderiv_eq v)⟩

end HasJet

end LeanK6.Divisibility.Algebraic.Affine
end
