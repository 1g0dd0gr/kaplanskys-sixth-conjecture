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

public import LeanK6.Rigidity.PeriodMaps.DiskTracks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

/-! §4.2. Choose basepoint paths from the total uncut row to the
original word. Joining the independent disk tracks and returning by
these paths gives an element of the original colored braid group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
  (p : List I) (m : ℕ)
local notation "P" => pieces C T m
local notation "A" => multiAction C T m
local notation "U" => fun p => Label.X (wordOf C p)
local notation "W" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T m

structure Arrival (i : (P).index) where
  size : (R i).length = p.length
  braid : DiskBraids.Disk p.length
  F : U (R i) ≃ₗ[k] U p
  track : Tracks C T braid F

theorem exists_arrival (i : (P).index) (h : hits C T m (tally p) i) :
    Nonempty (Arrival C T p m i) := by
  have hp : (R i).Perm p := tally_perm.mp h.2
  obtain ⟨f,hf⟩ := walk_of_perm C T hp
  obtain ⟨g,hg⟩ := hf.tracks hp.length_eq
  exact ⟨⟨hp.length_eq, g, f, hg⟩⟩

variable {C T p m} {i j : (pieces C T m).index}

def Arrival.fiber (a : Arrival C T p m i) :
    invSpace ((A).src i) ≃ₗ[k] invSpace (W p) :=
  (onInvEquiv _ _ (joinRows C T m i) (joinRows_equiv C T m i)).trans
    (onInvEquiv _ _ a.F (a.track.walk a.size).equiv)

theorem Arrival.read (a : Arrival C T p m i) (x : invSpace ((A).src i)) :
    (a.fiber x).val = a.F (joinRows C T m i x.val) := rfl

theorem Arrival.joined (a : Arrival C T p m i) (b : Arrival C T p m j)
    (f : (P).leaf i ≃ₗ[k] (P).leaf j) (hf : f ∈ (P).moves i j) :
    ∃ (v : DiskBraids.Disk p.length) (g : colored p),
      DiskTrack C T m i j p.length v ∧ g.val = b.braid * (v * a.braid⁻¹) ∧
      ∀ x : invSpace ((A).src i), artinOf C T p g (a.fiber x) =
        b.fiber (onInv _ _ f.toLinearMap ((A).moves f hf) x) := by
  obtain ⟨v, F, hv, hF, he⟩ := diskTrack_exists C T m p.length hf a.size
  have ht := (a.track.inv.cat hF).cat b.track
  let g : colored p := ⟨_, ht.labels⟩
  refine ⟨v, g, hv, rfl, ?_⟩
  intro x
  apply Subtype.ext
  rw [Tracks.artin (g:=g) ht]
  simp only [LinearEquiv.trans_apply, Arrival.read, LinearEquiv.symm_apply_apply, he, onInv_val]
  rfl

end LeanK6.PeriodMaps.Family
end
