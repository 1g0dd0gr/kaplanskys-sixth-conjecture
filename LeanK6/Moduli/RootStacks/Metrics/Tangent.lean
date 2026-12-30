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
public import LeanK6.Moduli.RootStacks.Metrics.Param

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
open Presentations NormalAction Orbifold RootComparison
open scoped unitInterval

local notation "U" => Algebraic.Presentation.atlas (presentation m r)
local notation "C₀" => RootSpace.atlas m r
local notation "S" => sphereAtlas m r
local notation "R" => refinement m r
local notation "D" => Fibered.PositiveFormStack.metric (metricStack m r) ()
local notation "N" => sphereNormal r (Fact.out : 2 ≤ m)

local notation "L" => labelledSpace r (Fact.out : 2 ≤ m)
local notation "W" => display m r

variable (x : (presentation m r).Obj)

local notation "π₀" => Presentation.point (presentation m r) x

def patchLift : Lift (K) (M) 0 := localLift (π₀) ((coordinatesAt m r (π₀)).source)

def normalMap := (patchLift x).φ ∘ parameter (D) x

theorem normal_zero : normalMap x 0 = 0 := by
  rw [normalMap,Function.comp_apply,parameter_zero]
  exact (patchLift x).zero

theorem normal_hol : ContDiffAt ℂ ∞ (normalMap x) 0 := by
  refine ContDiffAt.comp 0 ?_ (parameter_hol (D) x)
  rw [parameter_zero]
  exact (patchLift x).hol

theorem dimensions : Module.finrank ℂ (M).V = Module.finrank ℂ (K).E := by
  let p := origin m r
  obtain ⟨P⟩ := Patch.exists_at p
  have h := (P.tangent Fact.out).toLinearEquiv.finrank_eq
  change Module.finrank ℂ (CoordSpace (m-2)) =
    Module.finrank ℂ (stack r (Fact.out : 2 ≤ m)).K.E
  rw [h,(reconstruct p.proj).dimension Fact.out,finrank_euclideanSpace_fin]

theorem patch_surj : Function.Surjective (fderiv ℂ (patchLift x).φ 0) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dimensions (m:=m) (r:=r))).mp (patchLift x).immersion

theorem normal_surj : Function.Surjective (fderiv ℂ (normalMap x) 0) := by
  have a := (patchLift x).hol.differentiableAt (by simp)
  have b := (parameter_hol (D) x).differentiableAt (by simp)
  rw [normalMap,fderiv_comp _ (by rw [parameter_zero]; exact a) b,parameter_zero]
  exact (patch_surj x).comp (parameter_surj (D) x)

end LeanK6.Divisibility.RootMetric
end
