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

public import LeanK6.Moduli.MarkedSpheres.AttachLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Grafted
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

theorem saturated (u : Marked J r) :
    ∃ (g : Gauge n r) (x : Pair t s r), g • attachPair J hs x = u := by
  obtain ⟨p,hp⟩ := labelled_surj u.val
  have m : forget p.proj ∈ boundary J := hp.symm ▸ u.property
  obtain ⟨x,y,g,e⟩ := (boundary_iff J hs p).mp m
  refine ⟨turns n r g,(x,y),Subtype.ext ?_⟩
  rw [spin_val,attach_proj,rotate_turns]
  exact (congrArg Bundle.TotalSpace.proj e).trans hp

theorem attach_range : Set.range (attachPair J hs (r:=r)) = Set.range (attach J hs (r:=r)) := by
  change Set.range (attach J hs ∘ pairProjection t s r) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr pair_surj,Set.image_univ]

include ht hn in
theorem saturated_sheets (g : Gauge n r)
    (h : ∃ x : Pair t s r, g • attachPair J hs x ∈ Set.range (attachPair J hs)) :
    ∀ y : Pair t s r, g • attachPair J hs y ∈ Set.range (attachPair J hs) := by
  obtain ⟨x,z,e⟩ := h
  obtain ⟨u,⟨a,_⟩,_⟩ := attach_lift J ht hs hn z x g e.symm
  intro y
  exact ⟨_,(attach_act J ht hs u y).trans (by rw [a])⟩

include ht hn in
theorem attach_open : IsOpen (Set.range (attach J hs (r:=r))) := by
  let R := Set.range (attachPair J hs (r:=r))
  let W (g : Gauge n r) := Set.range (fun x : Pair t s r => g • attachPair J hs x)
  have closed (g : Gauge n r) : IsClosed (W g) := by
    change IsClosed (Set.range ((fun u => g • u) ∘ attachPair J hs))
    rw [Set.range_comp,attach_range,← Set.range_comp]
    exact (isCompact_range ((continuous_const_smul g).comp (attach_continuous J hs))).isClosed
  let bad := {g : Gauge n r // ¬ ∃ x : Pair t s r, g • attachPair J hs x ∈ R}
  have e : Rᶜ = ⋃ g : bad, W g.val := by
    ext u
    constructor
    · intro h
      obtain ⟨g,x,rfl⟩ := saturated J hs u
      exact Set.mem_iUnion.mpr ⟨⟨g,fun v => h (saturated_sheets J ht hs hn g v x)⟩,x,rfl⟩
    intro h
    obtain ⟨g,x,rfl⟩ := Set.mem_iUnion.mp h
    exact fun v => g.property ⟨x,v⟩
  rw [← attach_range,← isClosed_compl_iff]
  change IsClosed (Rᶜ)
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => closed _

include ht hn in
theorem attach_embedding : IsOpenEmbedding (attach J hs (r:=r)) :=
  ⟨((attach_continuous J hs).isClosedEmbedding (attach_injective J hs)).isEmbedding,
    attach_open J ht hs hn⟩

end Grafted

end LeanK6.Divisibility.Moduli
end
