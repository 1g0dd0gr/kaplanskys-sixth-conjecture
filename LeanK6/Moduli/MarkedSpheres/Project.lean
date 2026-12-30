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

public import LeanK6.Moduli.MarkedSpheres.Coordinates
public import LeanK6.Rigidity.SphereActions.Stacks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

def sign (i j : Fin m) : ℂˣ := if i ≤ j then 1 else -1

def power (r : ℕ) : OnePoint ℂ → OnePoint ℂ := OnePoint.map (fun z : ℂ => z ^ r)

@[simp] theorem power_coe (z : ℂ) : power r (z : OnePoint ℂ) = ((z ^ r : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem power_infty : power r OnePoint.infty = OnePoint.infty := rfl

def project (x : Stable m r) : Ratios m := fun i k j =>
  scale (sign i k / sign i j) (power r (x.val i k j))

variable [NeZero r]

theorem power_continuous : Continuous (power r) := by
  refine OnePoint.continuous_map (continuous_id.pow _) ?_
  rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_pow,Metric.cobounded_eq_cocompact]
  exact (tendsto_pow_atTop (NeZero.ne r)).comp tendsto_norm_cocompact_atTop

theorem project_continuous : Continuous (project (m:=m) (r:=r)) :=
  continuous_pi fun i => continuous_pi fun k => continuous_pi fun j =>
    (scale _).continuous.comp (power_continuous.comp (coord_continuous i k j))

theorem signed_pow (u : Roots m r) (i j : Fin m) :
    u.confVal j - u.confVal i = (sign i j : ℂ) * u.w i j ^ r := by
  rcases le_total i j with h|h
  · simp [sign,h,u.confVal_sub h]
  rcases h.eq_or_lt with h|h
  · simp [h,sign,u.diag,zero_pow (NeZero.ne r)]
  rw [← neg_sub,u.confVal_sub h.le,u.symm j i]
  simp [sign,h.not_ge]

theorem project_open (u : Roots m r) (i k j : Fin m) :
    project u.toStable i k j = ((normalize u.confVal i k j : ℂ) : OnePoint ℂ) := by
  change scale _ (power r ((u.w i k / u.w i j : ℂ) : OnePoint ℂ)) = _
  rw [power_coe,scale_coe,OnePoint.coe_eq_coe,normalize,signed_pow,signed_pow,
    Units.val_div_eq_div_val,div_pow,div_mul_div_comm]

theorem project_tendsto (x : Stable m r) (i k j : Fin m) :
    Tendsto (fun u : Roots m r => ((normalize u.confVal i k j : ℂ) : OnePoint ℂ))
      (stalk x) (𝓝 (project x i k j)) := by
  have h : Continuous (fun z : Stable m r => project z i k j) :=
    (scale _).continuous.comp (power_continuous.comp (coord_continuous i k j))
  have p : Tendsto Roots.toStable (stalk x) (𝓝 x) := tendsto_comap
  exact ((h.tendsto x).comp p).congr fun u => project_open u i k j

omit [NeZero r] in
theorem project_finite {x : Stable m r} {i k j : Fin m} :
    project x i k j ≠ OnePoint.infty ↔ x.val i k j ≠ OnePoint.infty := by
  unfold project
  induction x.val i k j using OnePoint.rec with
  | infty => simp
  | coe z => simp

theorem project_diag (x : Stable m r) (i k : Fin m) :
    project x i k i = ((0 : ℂ) : OnePoint ℂ) := by
  exact tendsto_nhds_unique_of_eventuallyEq (project_tendsto x i k i) tendsto_const_nhds
    (Eventually.of_forall fun _ => by simp [normalize])

theorem project_conf (r : ℕ) [NeZero r] (z : Fin m → ℂ) (hz : Function.Injective z) :
    ∃ u : Roots m r, project u.toStable =
      fun i k j => ((normalize z i k j : ℂ) : OnePoint ℂ) := by
  obtain ⟨u,h⟩ := exists_roots (r:=r) ⟨z,hz⟩
  refine ⟨u,?_⟩
  funext i k j
  rw [project_open,OnePoint.coe_eq_coe,normalize,normalize]
  exact congrArg₂ (· / ·) (h i k) (h i j)

end LeanK6.Divisibility.Moduli
end
