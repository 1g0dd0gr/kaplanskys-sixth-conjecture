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
public import LeanK6.Moduli.RootStacks.Metrics.Branch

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

def identified {a b : Room m r} (v : Arrows m r) (s : v.src = a.base)
    (t : v.tgt = b.base) : a.base ⟶ b.base :=
  eqToHom s.symm ≫ v.hom ≫ eqToHom t

theorem identified_arrow {a b : Room m r} (v : Arrows m r) (s : v.src = a.base)
    (t : v.tgt = b.base) :
    (⟨a.base,b.base,identified v s t⟩ : Arrows m r) = v := by
  rcases v with ⟨u,w,f⟩
  change u = a.base at s
  change w = b.base at t
  subst u w
  simp [identified]

theorem branches {Y : Type} [TopologicalSpace Y] {x : Y} {a b : Y → Room m r}
    {v : Y → Arrows m r} (h : ∀ᶠ z in 𝓝 x, ContinuousAt a z ∧ ContinuousAt b z ∧
      ContinuousAt v z ∧ (v z).src = (a z).base ∧ (v z).tgt = (b z).base) :
    ∃ t : Twisted m r, ∀ᶠ z in 𝓝 x, (b z).label = t • (a z).label := by
  obtain ⟨u,hu,o,hx⟩ := mem_nhds_iff.mp h
  let A : C(u,Room m r) := ⟨fun z => a z,continuous_iff_continuousAt.mpr
    fun z => (hu z.property).1.comp continuous_subtypeVal.continuousAt⟩
  let B : C(u,Room m r) := ⟨fun z => b z,continuous_iff_continuousAt.mpr
    fun z => (hu z.property).2.1.comp continuous_subtypeVal.continuousAt⟩
  let g : ∀ z, (A z).base ⟶ (B z).base :=
    fun z => identified (v z) (hu z.property).2.2.2.1 (hu z.property).2.2.2.2
  have cv : Continuous fun z : u => v z := continuous_iff_continuousAt.mpr
    fun z => (hu z.property).2.2.1.comp continuous_subtypeVal.continuousAt
  have d := Room.local_code A B g (cv.congr fun z =>
    (identified_arrow (v z) (hu z.property).2.2.2.1 (hu z.property).2.2.2.2).symm)
  let t := fun z => (Room.code (A z) (B z) (g z)).val
  refine ⟨(t ⟨x,hx⟩)⁻¹,?_⟩
  have nh : Filter.map (Subtype.val : u → Y) (𝓝 (⟨x,hx⟩ : u)) = 𝓝 x :=
    o.isOpenEmbedding_subtypeVal.map_nhds_eq _
  rw [← nh]
  change ∀ᶠ z in 𝓝 (⟨x,hx⟩ : u), (B z).label = (t ⟨x,hx⟩)⁻¹ • (A z).label
  filter_upwards [d.eventually_eq ⟨x,hx⟩] with z hz
  change t z = t ⟨x,hx⟩ at hz
  rw [← hz,← (Room.code (A z) (B z) (g z)).property]
  exact (inv_smul_smul _ _).symm

end LeanK6.Divisibility.RootMetric
end
