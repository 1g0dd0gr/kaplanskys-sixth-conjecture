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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Disc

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

def fill (f : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) f

theorem fill_eq (e : ContinuousAt f z) : fill f z = f z :=
  (e.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem fill_hol (h : Hol b z) (e : f =ᶠ[𝓝[≠] z] b) : Hol (fill f) z := by
  apply h.congr
  rw [Filter.EventuallyEq,eventually_nhdsWithin_iff] at e
  filter_upwards [e.eventually_nhds,h.near] with y q k
  have u : f =ᶠ[𝓝[≠] y] b := by
    by_cases a : y = z
    · subst y
      exact eventually_nhdsWithin_iff.mpr e
    exact mem_nhdsWithin_of_mem_nhds ((q.and (eventually_ne_nhds a)).mono fun _ t => t.1 t.2)
  exact ((k.cont.tendsto.mono_left nhdsWithin_le_nhds).congr' u.symm).limUnder_eq.symm

def pole (f : ℂ → ℂ) (w z : ℂ) := (analyticOrderNatAt f w:ℂ) / (z-w)

def polarSum (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) := ∑ w ∈ zeros f c R, pole f w z

def remainder (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := fun z => deriv f z/f z - polarSum f c R z

theorem pole_hol (k : z ≠ w) : Hol (pole f w) z :=
  (Hol.const _).div ((Hol.id _).sub (Hol.const w)) (sub_ne_zero.mpr k)

namespace Disc
variable (h : Disc f c R)
include h

theorem remainder_off (k : z ∈ closedBall c R) (a : f z ≠ 0) : Hol (remainder f c R) z := by
  have l := h.hol z k
  exact ((Hol.of_analytic l.analytic.deriv).div l a).sub
    (Hol.sum (f := pole f) fun w hw => pole_hol (by rintro rfl;exact a (h.mem.mp hw).2))

theorem remainder_hol (k : z ∈ closedBall c R) : Hol (fill (remainder f c R)) z := by
  by_cases a : f z ≠ 0
  · exact fill_hol (h.remainder_off k a) EventuallyEq.rfl
  have u := h.mem.mpr ⟨k,not_not.mp a⟩
  obtain ⟨g,b,e⟩ := log_split (h.hol z k).analytic (h.order k)
  have t : Hol (fun y => ∑ w ∈ (zeros f c R).erase z, pole f w y) z :=
    Hol.sum fun w hw => pole_hol (Finset.mem_erase.mp hw).1.symm
  refine fill_hol ((Hol.of_analytic b).sub t) ?_
  filter_upwards [e] with y l
  rw [remainder,l,polarSum,← Finset.add_sum_erase _ _ u,pole,add_sub_add_left_eq_sub]

theorem residue_cont (k : z ∈ sphere c R) : ContinuousAt (fun y => deriv f y / f y) z :=
  let l := h.hol _ (sphere_subset_closedBall k)
  (l.analytic.deriv.continuousAt.div l.cont (h.boundary _ k))

end Disc
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
