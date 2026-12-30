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

public import LeanK6.Rigidity.BoundaryForms.Images
public import LeanK6.Rigidity.BoundaryForms.Disk

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)

local notation "Ω" => stack r hm
local notation "V" => Dual ℂ (invSpace (Label.act (wordOf C p)))


include hi in
theorem centralCuts : Cuts (cut C T m i) m (p.length-1) := by
  refine ⟨(word_cuts C T hi.1 (hit_length m hi)).mono,?_⟩
  have h := cut_lt C T m i hi.1 m (m+1) (by omega) le_rfl
  rw [cut_last,hit_length m hi] at h
  exact Nat.le_sub_one_of_lt h

include hm hi in
theorem arity : 2 ≤ p.length-1 := hm.trans (centralCuts hi).size

abbrev centralHom (r : ℕ) : Twisted m r →* Twisted (p.length-1) r :=
  band r (centralCuts hi)

abbrev Central (r : ℕ) [NeZero r] := Slice hm (arity hm hi) (centralHom hi r)

theorem central_exists (r : ℕ) [NeZero r] : Nonempty (Central hm hi r) :=
  Slice.band_realized r hm (centralCuts hi)

omit [NeZero r] in
theorem central_outside (g : Twisted m r) :
    band r (outside_cuts p.length) (centralHom hi r g) = wordBand m hi g :=
  DFunLike.congr_fun (band_comp (centralCuts hi) (outside_cuts p.length)
    (word_cuts C T hi.1 (hit_length m hi))) g

def orderedMark : Twisted (p.length-1) r →* G :=
  (D.at c.braid).comp (band r (outside_cuts p.length))

theorem ordered_range : (orderedMark D c).range = D.disk.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨conjDisk r c.braid (band r (outside_cuts p.length) x),rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact D.outside c.braid x

omit [NeZero r] in
theorem ordered_restrict (g : Twisted m r) :
    orderedMark D c (centralHom hi r g) = (restriction D c hi).f g :=
  congrArg (D.at c.braid) (central_outside hi g)

abbrev orderedRep : Twisted (p.length-1) r →* End ℂ V := u.T.comp (orderedMark D c)

abbrev orderedH : H1 (orderedRep D c) := cls (u.pull (orderedMark D c))

include sem in
theorem ordered_semisimple : Semisimple (orderedRep D c) :=
  semisimple_range u.T D.disk _ (D.outside c.braid)
    (fun y => ⟨conjDisk r c.braid (band r (outside_cuts p.length) y),rfl⟩) sem

abbrev orderedSystem := system (arity hm hi) (orderedRep D c)

abbrev orderedClass := descend (arity hm hi) (orderedRep D c) (orderedH D c)

abbrev orderedPeriods := periods (arity hm hi) (orderedRep D c)
  (ordered_semisimple D sem c) (orderedH D c)

abbrev orderedField := field (arity hm hi) (orderedRep D c) (orderedH D c)

omit [NeZero r] in
theorem identify_fiber (g : Twisted m r) (v : V) :
    (restriction D c hi).fiber (orderedRep D c (centralHom hi r g) v) =
      (restriction D c hi).T g ((restriction D c hi).fiber v) := by
  change (restriction D c hi).fiber (u.T (orderedMark D c (centralHom hi r g)) v) = _
  rw [ordered_restrict D hi c,(restriction D c hi).flat]

omit [NeZero r] in
theorem identify_cochain :
    cls (restriction D c hi).period =
      Canonical.mapH ((orderedRep D c).comp (centralHom hi r)) (restriction D c hi).T
        (restriction D c hi).fiber (identify_fiber D hi c)
        (Cochain.restrict (orderedRep D c) (centralHom hi r) (orderedH D c)) := by
  apply congrArg (Submodule.Quotient.mk (p := LinearMap.range (Cochain.diff (restriction D c hi).T)))
  refine Subtype.ext (funext fun g => ?_)
  exact congrArg (fun t => (restriction D c hi).fiber (u.b t)) (ordered_restrict D hi c g).symm


end LeanK6.Divisibility.RootForms
end
