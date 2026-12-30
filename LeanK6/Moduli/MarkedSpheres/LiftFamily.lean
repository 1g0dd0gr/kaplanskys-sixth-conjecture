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

public import LeanK6.Moduli.MarkedSpheres.Germ

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve.Family
variable {Y : Type*} [TopologicalSpace Y] [NeZero r] (F : Family m r Y)
variable (hm : 2 ≤ m) {C : Tree m} {x : Stable m r}

structure Lift (hm : 2 ≤ m) (C : Tree m) (U : Set Y) where
  point : ContinuousMap U (Stable m r)
  region : ∀ u, point u ∈ C.vicinity
  arrow : ∀ u, Arrow hm (standard (region u)) (F.atPoint u.val)
  continuous : ∀ k, Continuous fun u => (arrow u).scale k

theorem lift_chart (c : Chart C x) (y : Y) (e : (F.atPoint y).base = forget x) :
    ∃ U : Set Y, IsOpen U ∧ ∃ (hy : y ∈ U) (L : F.Lift hm C U),
      L.point ⟨y,hy⟩ = x ∧ ∀ u : U, L.point u ∈ c.U := by
  have q : (F.atPoint y).base ∈ c.base := ⟨x,c.center,e.symm⟩
  obtain ⟨t,ht⟩ := F.near_basis hm (c.base_subset q)
  obtain ⟨U,sub,o,hy⟩ := mem_nhds_iff.mp (Filter.inter_mem ht
    (F.base.continuousAt.preimage_mem_nhds (c.base_open.mem_nhds q)))
  have h (u : U) : F.Basis hm C u.val (t u.val) := (sub u.property).1.1
  have a (u : U) : (F.atPoint u.val).base ∈ c.base := (sub u.property).2
  have cont (k : Index m) : Continuous fun u : U => t u.val k :=
    continuous_iff_continuousAt.mpr fun u =>
      ((sub u.property).1.2 k).comp (f:=Subtype.val) continuous_subtypeVal.continuousAt

  let p : U → c.space := fun u => (h u).point c (a u)
  have pc : Continuous p := by
    apply continuous_induced_rng.mpr
    change Continuous fun u : U =>
      ((F.atPoint u.val).base,fun V : C.Node => t u.val (.inr (Tree.cut V)) *
        (F.atPoint u.val).sectionVal (.inr (Tree.cut V)))
    exact (F.base.comp continuous_subtypeVal).prodMk (continuous_pi fun V =>
      (cont _).mul ((F.sections _).comp continuous_subtypeVal))
  let L : F.Lift hm C U :=
    ⟨⟨c.enter hm ∘ p,(c.enter_continuous hm).comp pc⟩,fun u => c.enter_vicinity hm (p u),
      fun u => (h u).arrow c (a u),cont⟩
  exact ⟨U,o,hy,L,c.center_fiber hm (p:=p ⟨y,hy⟩) e,fun u => c.enter_mem hm (p u)⟩

theorem lift_at (y : Y) (e : (F.atPoint y).base = forget x) :
    ∃ U : Set Y, IsOpen U ∧ ∃ (hy : y ∈ U) (L : F.Lift hm (reconstruct x) U), L.point ⟨y,hy⟩ = x := by
  obtain ⟨c⟩ := chart_exists (reconstruct_coord x).symm
  obtain ⟨U,o,hy,L,s,-⟩ := F.lift_chart hm c y e
  exact ⟨U,o,hy,L,s⟩

theorem lift_near (y : Y) : ∃ (U : Set Y) (C : Tree m), IsOpen U ∧ y ∈ U ∧ Nonempty (F.Lift hm C U) := by
  obtain ⟨x,e⟩ := forget_surjective r (F.atPoint y).base
  obtain ⟨U,o,hy,L,-⟩ := F.lift_at hm y e.symm
  exact ⟨U,_,o,hy,⟨L⟩⟩

end RootCurve.Family

end LeanK6.Divisibility.Moduli
end
