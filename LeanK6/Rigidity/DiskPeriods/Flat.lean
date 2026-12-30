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

public import LeanK6.Rigidity.DiskPeriods.Interval
public import LeanK6.ColoredSpheres.Cabling.Powers
public import LeanK6.ColoredSpheres.Cabling.Generators

@[expose] public section
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
open LeanK6.Statements.Boundary
open Module DiskBraids DiskBraids.Cable Harmonic Canonical FourFaces
open scoped TensorProduct
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 8100

namespace LeanK6.Divisibility.BoundaryRigidity.Disks
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J] [IsSemisimpleRing J]
    {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J}
local notation "U" => fun p => Label.X (wordOf C p)
local notation "Act" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T
local notation "P" => pieces C T
local notation "dcut" => DiskBraids.Cable.cut C T

variable {p : List ι} {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {m : ℕ} {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hits C T m (tally p) i)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)
local notation "W" => invSpace (Action.src (multiAction C T m) i)
local notation "Q" => quotientMap C T m i
local notation "Proj" => LinearMap.comp (block_section C T m i) (LinearMap.rangeRestrict (Q))
local notation "F" => joinRows C T m i

omit [IsSemisimpleRing J] in
theorem read_turn [FiniteDimensional ℂ W] {a b : ℕ} (hab : a < b) (hb : b ≤ m)
    {L : U (R m i) ≃ₗ[ℂ] U (R m i)}
    (ht : Tracks C T (twist (R m i).length (dcut m i a) (dcut m i b - dcut m i a)) L)
    (x : W) :
    F (primal (restriction D c hi).T (geo r m a b) x).val = L (F x.val) := by
  rw [c.size] at ht
  have t := (c.track.inv.cat ht).cat c.track
  let β : colored p := ⟨_,t.labels⟩
  have path : u.T ((restriction D c hi).f (geo r m a b)) = u.T (law.push β) := by
    change u.T (D.at c.braid (wordBand m hi (geo r m a b))) = _
    rw [wordBand_geo hi hab hb]
    exact D.read_at _ _ β rfl
  have e := primal_read (restriction D c hi).T u.T (artinOf C T p) (restriction D c hi).f
    law.push c.fiber (fun g y => (restriction D c hi).flat g y) law.read (geo r m a b) β path x
  have z := congrArg Subtype.val e
  rw [Tracks.artin (g := β) t] at z
  simp only [LinearEquiv.trans_apply, Arrival.read, LinearEquiv.symm_apply_apply] at z
  exact c.F.injective z

theorem proj_word (x : W) :
    onWord C T m i (F x.val) = F ((Proj) x).val :=
  onWord_join C T m i x.val

include hs hC in
theorem proj_flat [FiniteDimensional ℂ W] (g : Twisted m r) :
    Commute (primal (restriction D c hi).T g) (Proj) := by
  apply Powers.commute_of_geo'
  intro a b hab hb
  obtain ⟨L,ht,eq⟩ := interval C T hs hC m i a b hab hb
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply (F).injective
  simp only [mul_apply_eq_comp,read_turn D c hi hab hb ht,← proj_word,eq]

include hs hC in
theorem dual_flat (g : Twisted m r) (φ : Dual ℂ W) :
    uncutMap Q ((block_section C T m i).dualMap ((restriction D c hi).T g φ)) =
    (restriction D c hi).T g (uncutMap Q ((block_section C T m i).dualMap φ)) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  apply LinearMap.ext
  intro x
  change (restriction D c hi).T g φ ((Proj) x) = _
  have ge := LinearMap.congr_fun (proj_flat D c hi hs hC g⁻¹).eq x
  have r (ψ : Dual ℂ W) (v : W) :
      (restriction D c hi).T g ψ v = ψ (primal (restriction D c hi).T g⁻¹ v) := by
    rw [primal_apply,inv_inv]
  rw [r,r]
  exact congrArg φ ge

end LeanK6.Divisibility.BoundaryRigidity.Disks
