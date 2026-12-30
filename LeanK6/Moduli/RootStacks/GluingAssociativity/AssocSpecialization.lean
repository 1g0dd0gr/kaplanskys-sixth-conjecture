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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocAtScale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open Moduli.RootCurve
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
local notation "O" => complexPoint
variable [hn : Fact (2 ≤ n)]


theorem room_live (P : Plan d n) (x : ∀ i, Room (d i) r) (k : Index n)
    (h : (P.rooms x).base.sectionVal k = 0) :
    Live (P.tree (fun i => (x i).base.tree)) k := by
  rw [← P.rooms_tree x]
  by_contra b
  have d : IsUnit ((P.rooms x).base.sectionVal k) := isUnit_off (seed _) b
  exact d.ne_zero h

theorem chart_live (P : Plan d n) (X : ∀ i, On (d i) r O) (k : Index n)
    (h : ((evaluateCurve n r).obj (P.stack X)).sectionVal k = 0) :
    Live (P.tree (fun i => (charts X i).tree)) k := by
  by_contra b
  have d : IsUnit ((P.tile (charts X)).value.sectionVal k) :=
    isUnit_off (P.tile (charts X)).value b
  have z : (Framed.scale (P.readAt X) k : ℂ) * (P.tile (charts X)).value.sectionVal k = 0 :=
    (Frame.Transport.sections (P.readAt X) k).trans h
  exact ((Framed.scale (P.readAt X) k).isUnit.mul d).ne_zero z

theorem Same.label_comparison [Finite ι] (e : P.Same Q) (x : ∀ i, Reading (d i) r) :
    (P.total x).encode (Q.total x) (e.component (points x)) = e.roomHop (bases x) := by
  apply ((P.total x).encode_iff (Q.total x) _ _).mpr
  apply RootCurve.Arrow.ext
  intro k
  by_cases z : (Q.rooms (bases x)).base.sectionVal k = 0
  · have b := (live_iff (e.tree _) k).mpr (Q.room_live (bases x) k z)
    have a := (live_iff (e.tree _) k).mpr (Q.chart_live (points x) k (by
      rw [← (Q.outgoing x).sections k,z,mul_zero]))
    change ((evaluateCurve n r).map (e.component (points x))).scale k *
      (Q.outgoing x).scale k = (P.outgoing x).scale k *
        (Room.transfer (e.roomHop (bases x))).scale k
    rw [e.hop_scale _ k b,mul_one,outgoing_scale,outgoing_scale,← mul_assoc,
      e.component_scale _ k a,e.scalar _ _ k a]
  exact mul_right_cancel₀ z
    ((RootCurve.Arrow.sections _ k).trans (RootCurve.Arrow.sections _ k).symm)

theorem Same.label_identity [Finite ι] (e : P.Same Q) (x : ∀ i, Reading (d i) r) :
    ((P.total x).encode (Q.total x) (e.component (points x))).val = 1 :=
  congrArg Subtype.val (e.label_comparison x)

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
