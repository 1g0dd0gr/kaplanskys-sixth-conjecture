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
public import LeanK6.SphereIntegrality.FamiliesOfForms.CompleteMean
public import LeanK6.SphereIntegrality.WeightProfiles.Realize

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

variable [FiniteDimensional ℂ E]

theorem complete_estimate (h : x ∈ ball p Z.δ)
    (k : ∀ᶠ y in 𝓝 x, PairBound D Z.function y) :
    A.Estimate (D.complete Z.function) x := by
  obtain ⟨C,c,a⟩ := k.self_of_nhds
  refine ⟨C,c,?_⟩
  filter_upwards [k,coherent (D.sub (base h)),isOpen_ball.eventually_mem h,a.eventually_nhds]
    with y u r b v i j e
  have m := D.sub (base b)
  have := good_neBot (base b)
  have t : Tendsto (fun z => z) (𝓝[D.good] y) (𝓝 y) := nhdsWithin_le_nhds
  have l (i : A.ι y) : Tendsto (A.localξ y i) (𝓝[D.good] y) (𝓝 (A.ξ y i)) := by
    simpa only [localξ_self] using (localξ_cont m i).tendsto.mono_left
      (nhdsWithin_le_nhds (s := D.good))
  apply le_of_tendsto_of_tendsto ((first_limit b u i).sub (first_limit b u j)).norm
    ((tendsto_const_nhds.mul (t.sub tendsto_const_nhds).norm).mul ((l i).sub (l j)).norm)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [v,r,first_near m] with z d g w n
  apply d n (A.first y i z) (A.first y j z)
  rw [g,g,w,w,e]

theorem integrate (Z : D.Cylinder p) : A.IntegrableAt p := by
  refine ⟨D.complete Z.function,?_⟩
  filter_upwards [Z.pair_near.eventually_nhds,ball_mem_nhds p Z.dp] with x k h
  exact ⟨complete_deriv h,complete_estimate h k⟩

end Cylinder
end Data

theorem Holomorphic.integrable [FiniteDimensional ℂ E] (h : A.Holomorphic) (m : p ∈ A.U) :
    A.IntegrableAt p := by
  obtain ⟨D,a⟩ := data h m
  obtain ⟨Z⟩ := Data.cylinder a
  exact Z.integrate

end FormFamily

theorem primitive_theorem : PrimitiveTheorem :=
  fun _ h m => h.integrable m

theorem harmonic_tilts : HarmonicTilts :=
  tilts_of_primitive primitive_theorem

theorem sphere_tilts : SphereTilts :=
  sphere_of_harmonic harmonic_tilts

end Tilt
end SphereIntegrality
end
