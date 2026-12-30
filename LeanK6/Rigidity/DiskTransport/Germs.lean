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

public import LeanK6.Rigidity.DiskTransport.Compact
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

structure Germ (Y : Type*) [TopologicalSpace Y] where
  value : Y × ℂ → ℂ
  slope : Y × ℂ → ℂ
  zero : ∀ y, value (y,0) = 0
  frame : ∀ y, slope (y,0) ≠ 0
  limit : ∀ y, ContinuousAt slope (y,0)
  chart : ∀ y, ∀ᶠ p in 𝓝 (y,(0:ℂ)), ContinuousAt value p ∧
    HasDerivAt (fun z => value (p.1,z)) (slope p) p.2

namespace Germ
variable {Y : Type*} [TopologicalSpace Y] (f : Germ Y)

def derivative (y : Y) := f.slope (y,0)

theorem continuous_derivative : Continuous f.derivative :=
  continuous_iff_continuousAt.mpr fun y =>
    (f.limit y).comp (f:=fun y => (y,0)) (continuous_id.prodMk continuous_const).continuousAt

def Regular (ρ : ℝ) : Prop :=
  ∀ y, (∀ z, ‖z‖ ≤ ρ → ContinuousAt f.value (y,z) ∧
      HasDerivAt (fun w => f.value (y,w)) (f.slope (y,z)) z ∧ f.slope (y,z) ≠ 0) ∧
    Set.InjOn (fun z => f.value (y,z)) (Metric.closedBall 0 ρ)

theorem shrink [CompactSpace Y] : ∃ ρ, 0 < ρ ∧ f.Regular ρ := by
  let P (p : Y × ℂ) := (ContinuousAt f.value p ∧
    HasDerivAt (fun z => f.value (p.1,z)) (f.slope p) p.2) ∧
      ‖f.slope p - f.derivative p.1‖ < ‖f.derivative p.1‖/2
  have openP (y : Y) : ∀ᶠ p in 𝓝 (y,(0:ℂ)), P p := by
    apply (f.chart y).and
    have c := f.continuous_derivative.comp (continuous_fst (Y:=ℂ))
    exact ((f.limit y).sub c.continuousAt).norm.eventually_lt
      (c.continuousAt.norm.div_const 2) (by
        change ‖f.slope (y,0) - f.slope (y,0)‖ < ‖f.slope (y,0)‖/2
        rw [sub_self,norm_zero]
        exact half_pos (norm_pos_iff.mpr (f.frame y)))
  obtain ⟨ρ,hρ,A⟩ := uniform_radius P openP
  have B (y : Y) (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) ρ) : P (y,z) :=
    A y z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  refine ⟨ρ,hρ,fun y => ⟨fun z h => ⟨(A y z h).1.1,(A y z h).1.2,?_⟩,?_⟩⟩
  · intro e
    have h' : ‖f.slope (y,z) - f.derivative y‖ < ‖f.derivative y‖/2 := (A y z h).2
    rw [e,zero_sub,norm_neg] at h'
    linarith [norm_nonneg (f.derivative y)]
  intro z hz w hw h
  by_contra he
  let F (z : ℂ) := f.value (y,z) - f.derivative y * z
  let D (z : ℂ) := f.slope (y,z) - f.derivative y
  have deriv (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) ρ) : HasDerivAt F (D u) u := by
    have d : HasDerivAt (fun z => f.derivative y * z) (f.derivative y) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (f.derivative y)
    exact (B y u hu).1.2.sub d
  have bound (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) ρ) :
      ‖D u‖ ≤ ‖f.derivative y‖/2 := (B y u hu).2.le
  have e := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (deriv u hu).hasDerivWithinAt) bound hz hw
  have s : F w - F z = f.derivative y * (z-w) := by
    dsimp only [F]
    rw [show f.value (y,z) = f.value (y,w) from h]
    ring
  rw [s,norm_mul,norm_sub_rev] at e
  exact (not_lt.mpr e) (mul_lt_mul_of_pos_right
    (half_lt_self (norm_pos_iff.mpr (f.frame y))) (norm_sub_pos_iff.mpr (Ne.symm he)))

theorem regular_ne {ρ : ℝ} (h : f.Regular ρ) (y : Y) {z : ℂ} (hz : ‖z‖ ≤ ρ) (ne : z ≠ 0) :
    f.value (y,z) ≠ 0 := by
  intro e
  apply ne
  refine (h y).2 ?_ ?_ (e.trans (f.zero y).symm)
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  · simpa only [Metric.mem_closedBall,dist_self] using (norm_nonneg z).trans hz

end Germ

end LeanK6.Divisibility.RootForms.Collar
end
