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

public import LeanK6.Rigidity.TangentDirections.FlowAngle
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open scoped NNReal
open Metric

structure Uniform (X : ℝ × ℂ → ℂ) where
  smooth : ContDiff ℝ ∞ X
  K : ℝ≥0
  L : ℝ≥0
  bound : ∀ t z, ‖X (t,z)‖ ≤ L
  lip : ∀ t, LipschitzWith K (fun z => X (t,z))

namespace Uniform

variable {X : ℝ × ℂ → ℂ} (h : Uniform X)

include h in
theorem local_path (t : ℝ) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ f : ℝ → ℂ, f 0 = z ∧ ∀ s ∈ Ioo (-r) r, HasDerivAt f (X (t,f s)) s := by
  let a : ℝ≥0 := ⟨h.L*r,by positivity⟩
  let t₀ : Icc (-r) r := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  have hl : IsPicardLindelof (fun _ w => X (t,w)) t₀ z a 0 h.L h.K :=
    IsPicardLindelof.of_time_independent (fun w _ => h.bound t w) (h.lip t).lipschitzOnWith
      (by simp [t₀,a]; exact le_rfl)
  obtain ⟨f,h₀,d⟩ := hl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,h₀,fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

include h in
theorem global_path (t : ℝ) (z : ℂ) :
    ∃ f : ℝ → ℂ, f 0 = z ∧ ∀ s, HasDerivAt f (X (t,f s)) s := by
  choose g g₀ d using h.local_path t z
  let r (s : ℝ) := |s|+1
  have rp (s) : 0 < r s := by unfold r; positivity
  let u (s) := g (r s) (rp s)
  have m (x : ℝ) : x ∈ Ioo (-r x) (r x) := abs_lt.mp (lt_add_one _)
  let f (s) := u s s
  have e (s x : ℝ) (hx : x ∈ Ioo (-r s) (r s)) : f x = u s x := by
    let R := min (r x) (r s)
    have hp : 0 < R := lt_min (rp x) (rp s)
    have j : x ∈ Ioo (-R) R := abs_lt.mp (lt_min (abs_lt.mpr (m x)) (abs_lt.mpr hx))
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ w => X (t,w)) (s := fun _ => univ)
      (f := u x) (g := u s) (fun _ _ => (h.lip t).lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-R) R from ⟨neg_neg_of_pos hp,hp⟩)
      (fun a ha => ⟨d _ (rp x) _ (abs_lt.mp (lt_of_lt_of_le (abs_lt.mpr ha)
        (min_le_left _ _))),mem_univ _⟩)
      (fun a ha => ⟨d _ (rp s) _ (abs_lt.mp (lt_of_lt_of_le (abs_lt.mpr ha)
        (min_le_right _ _))),mem_univ _⟩)
      ((g₀ _ (rp x)).trans (g₀ _ (rp s)).symm) j
  refine ⟨f,g₀ _ (rp 0),fun s => ?_⟩
  exact (d _ (rp s) _ (m s)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds (m s).1 (m s).2) (e s))

def run (t : ℝ) (z : ℂ) : ℝ → ℂ := (h.global_path t z).choose

@[simp] theorem run_zero (t : ℝ) (z : ℂ) : h.run t z 0 = z :=
  (h.global_path t z).choose_spec.1

theorem deriv (t : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (h.run t z) (X (t,h.run t z s)) s := (h.global_path t z).choose_spec.2 s

theorem unique {t : ℝ} {z : ℂ} {f : ℝ → ℂ} (e : f 0 = z)
    (d : ∀ s, HasDerivAt f (X (t,f s)) s) : h.run t z = f :=
  ODE_solution_unique_univ (v := fun _ w => X (t,w)) (s := fun _ => univ)
    (fun _ => (h.lip t).lipschitzOnWith) (fun s => ⟨h.deriv t z s,mem_univ _⟩)
    (fun s => ⟨d s,mem_univ _⟩) ((h.run_zero t z).trans e.symm)

theorem run_add (t : ℝ) (z : ℂ) (a b : ℝ) :
    h.run t (h.run t z a) b = h.run t z (a+b) := by
  apply congrFun (h.unique (f := fun s => h.run t z (a+s)) (by rw [add_zero]) ?_)
  intro s
  simpa [Function.comp_def] using (h.deriv t z (a+s)).scomp s ((hasDerivAt_id' s).const_add a)

@[simp] theorem undo (t : ℝ) (z : ℂ) (a : ℝ) :
    h.run t (h.run t z a) (-a) = z := by rw [h.run_add,add_neg_cancel,h.run_zero]

end Uniform

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
