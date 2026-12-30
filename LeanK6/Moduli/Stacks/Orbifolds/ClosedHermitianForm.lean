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

public import LeanK6.Moduli.Stacks.Orbifolds.Paved
public import LeanK6.Rigidity.HarmonicForms.MetricAtlas
public import LeanK6.Rigidity.HarmonicForms.Radial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Topology Filter Metric Set Harmonic.Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Universal

variable {X Γ : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)

theorem small_charts (x : X) :
    letI := K.top
    ∀ s ∈ 𝓝 x, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ s := by
  let _ := K.top
  intro s hs
  have h₀ : (0 : K.E) ∈ ball 0 (K.r x) := mem_ball_self (K.pos x)
  have h : K.c x ⁻¹' s ∈ 𝓝 (0 : K.E) :=
    ((K.cont x).continuousAt (isOpen_ball.mem_nhds h₀)).preimage_mem_nhds (by rwa [K.centre])
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds h₀) h)
  let U := ball (0 : K.E) δ
  have inc : U ⊆ ball 0 (K.r x) := sub.trans inter_subset_left
  let f : U → X := fun z => K.c x z.val
  have cont : Continuous f := continuousOn_iff_continuous_domRestrict.mp ((K.cont x).mono inc)
  have op : IsOpenMap f := by
    intro W hW
    change IsOpen ((K.c x ∘ Subtype.val) '' W)
    rw [image_comp]
    refine K.image x _ ?_ (isOpen_ball.isOpenMap_subtypeVal W hW)
    rintro _ ⟨z,_,rfl⟩
    exact inc z.property
  have : ContractibleSpace (range f) := (K.chart x).real.contractible hδ inc cont op
  refine ⟨range f,⟨⟨0,mem_ball_self hδ⟩,K.centre x⟩,op.isOpen_range,inferInstance,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (sub z.property).2

theorem local_paths : letI := K.top; LocallyPathConnectedSpace X := by
  let _ := K.top
  constructor
  intro x
  rw [hasBasis_self]
  intro s hs
  obtain ⟨U,hx,op,hu,sub⟩ := small_charts K x s hs
  exact ⟨U,op.mem_nhds hx,isPathConnected_iff_pathConnectedSpace.mpr inferInstance,sub⟩

def chart_regions : letI := K.top; Regions X := by
  let _ := K.top
  choose U hm ho hs _ using fun x => small_charts K x univ univ_mem
  exact ⟨U,hm,ho,hs⟩

theorem kahler_simply_connected [Nonempty X]
    {S : Type v} [TopologicalSpace S] {N : Type w} [Group N] [MulAction N S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {P : S → X}
    (h : letI := K.top; Spheres.Paving P N) : letI := K.top; SimplyConnectedSpace X := by
  let _ := K.top
  have := local_paths K
  have := K.conn
  have : ConnectedSpace X := ⟨inferInstance⟩
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  exact simply_connected h (chart_regions K)

end Universal

end LeanK6.Divisibility.Orbifold
end
