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

public import LeanK6.Rigidity.Pentagon.Integrate
public import LeanK6.Rigidity.DiskTransport.Dual
public import LeanK6.Rigidity.BoundaryForms.Disk

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))
variable {m : ℕ} {hm : 2 ≤ m} {i : (pieces C T m).index} {hi : hits C T m (tally p) i}
    (c : Arrival C T p m i) {D} (A : Block D hm hi)

local notation "L" => orderedSystem D hm hi c
local notation "U" => centralFamily hm hi r
local notation "Ω" => stack r hm
local notation "Ω'" => stack r (arity hm hi)

def Agrees (F : Central hm hi r) : Prop :=
  ∀ x v, orderedField D hm hi c (F.lift x) (F.direction x v) =
    (L).parallel (F.compare x) ((A.dual c F).app _ (A.value x v))

include sem in
theorem transport {d d' : Complements C T m i r} (γ : d ⟶ d') :
    Agrees c A ((U).slice d') := by
  intro x v
  let F := (U).slice d'
  have ss := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  refine (F.derivative_compare (L) ss (orderedClass D hm hi c) x v).trans ?_
  apply congrArg ((L).parallel (F.compare x))
  exact (central_tangent D sem hm hi c γ x v).trans
    ((congrArg ((L).parallel ((U).total.map (𝟙 (rootPoint x.proj) ×ₘ γ)))
      (A.dual_field sem c ((U).slice d) x v)).trans (A.transport_dual c γ _ (A.value x v)))

include sem in
theorem evaluate (F : Central hm hi r) (hF : Agrees c A F)
    (x : Labelled m r) (v : (Ω).K.E) (w : invSpace (Action.src (multiAction C T m) i)) :
    letI := fiber_finite (C := C) (T := T) (p := p) m hi
    Tangent.differential Ω ((Ω).form A.ρ A.a) x v ((quotientMap C T m i).rangeRestrict w) =
      Tangent.pullForm F.chart (s := Ω) (t := Ω') F.hol
        ((Ω').form (orderedRep D c) (orderedH D c)) x v (c.fiber w) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  have a := specialize_read D hm hi c F x ((A.dual c F).app _ (A.value x v))
  rw [A.dual_app,← hF x v] at a
  have b := read_flat hm A.ρ (restriction D c hi).T (uncutMap (quotientMap C T m i))
    (A.intertwines c) x (A.value x v)
  have eq := b.symm.trans a
  have y := read_field hm A.ρ A.split A.a x v
  have z := read_field (arity hm hi) (orderedRep D c) (ordered_semisimple D sem c) (orderedH D c)
    (F.lift x) (F.direction x v)
  exact (congrArg (fun l => l ((quotientMap C T m i).rangeRestrict w)) y.symm).trans
    ((congrArg (fun l => l w) eq).trans (congrArg (fun l => l (c.fiber w)) z))

end LeanK6.Divisibility.RootForms.Refinement
end
