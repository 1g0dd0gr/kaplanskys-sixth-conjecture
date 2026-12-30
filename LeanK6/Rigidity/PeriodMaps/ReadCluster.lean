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

public import LeanK6.Rigidity.PeriodMaps.TrackRows
public import LeanK6.Rigidity.PeriodMaps.DualRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5500

/-!
# Based motions on a tensor of clusters
A smoothing path identifies a loop with a conjugated word. The
operator on the invariant tensor then follows from the action on the word
of leaves and inverse transport on the coefficient dual.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] {C : I → Label k J} {T : Crossing k J} {p : List I}
  {G : Type*} [Group G] {H X : Type} [Group H]
  {u : Period k G (Dual k (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {m : ℕ}
  (d : TrackRows law m H X)

local notation "P" => pieces C T m
local notation "W" => fun i => invSpace (Action.src (multiAction C T m) i)
local notation "hit" => hits C T m (tally p)
local notation "U" => fun i => Label.X (wordOf C (rows C T m i))
local notation "F" => joinRows C T m

/-- The loop `h` acts on the uncut block of the sphere as the disk braid `w`,
transported along the arrival path. As in the paper, the equality is one of
operators: in the group of the sphere the two loops differ by rotations of
the markings, which act trivially here. -/
def TrackRows.routed (i : (P).index) (hi : hit i) (h : H) (w : DiskBraids.Disk p.length) : Prop :=
  ∀ b : colored p, b.val = (d.anchor i hi).braid * (w * (d.anchor i hi).braid⁻¹) →
    u.T ((d.b i).f h) = u.T (law.push b)

theorem TrackRows.routed_read (i : (P).index) (hi : hit i) [FiniteDimensional k (W i)]
    (h : H) (w : DiskBraids.Disk p.length) (path : d.routed i hi h w)
    (L : Module.End k ((P).leaf i))
    (track : ∃ f : U i ≃ₗ[k] U i, Tracks C T w f ∧ ∀ x, f (F i x) = F i (L x))
    (x : W i) : (primal (d.b i).T h x).val = L x.val := by
  obtain ⟨f,hf,eq⟩ := track
  let a := d.anchor i hi
  have ht := (a.track.inv.cat hf).cat a.track
  let b : colored p := ⟨_, ht.labels⟩
  have flat (g : H) (y) :
      a.fiber.toLinearMap.dualMap (u.T ((d.b i).f g) y) =
        (d.b i).T g (a.fiber.toLinearMap.dualMap y) := by
    have he : (d.b i).fiber = a.fiber.toLinearMap.dualMap := d.identify i hi
    rw [← he]
    exact (d.b i).flat g y
  have e := primal_read (d.b i).T u.T (artinOf C T p) (d.b i).f law.push
    a.fiber flat law.read h b (path b rfl) x
  have z := congrArg Subtype.val e
  rw [Tracks.artin (g := b) ht] at z
  simp only [LinearEquiv.trans_apply, Arrival.read, LinearEquiv.symm_apply_apply, eq] at z
  exact (F i).injective (a.F.injective z)

end LeanK6.PeriodMaps.Family
end
