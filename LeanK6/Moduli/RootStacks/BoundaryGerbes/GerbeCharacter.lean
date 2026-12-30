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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeReading

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)


omit [Fact (2 ≤ m)] in
theorem fixed_factor (i : Option (Fin m)) (z : Four.Root r) (A : Distance m) :
    A.factor (turns m r (atMark r i z)) = if i = none then angle r z else 1 :=
  phase_pair i z A.ne

theorem fixed_weight (i : Option (Fin m)) (z : Four.Root r) (C : Moduli.Tree m) (k : Index m) :
    weightAt hm C (turns m r (atMark r i z)) k = if k = .inl i then angle r z else 1 := by
  rcases k with j|P
  · cases j with
    | none =>
      change (C.marking hm none).factor _ = _
      rw [fixed_factor]
      cases i <;> simp
    | some j =>
      change (phase r j j (atMark r i z) * (C.marking hm (some j)).factor _)⁻¹ = _
      rw [phase_mark,fixed_factor]
      cases i with
      | none => simp
      | some a => by_cases e : a = j <;> simp [e,Ne.symm,eq_comm]
  change P.factor C (turns m r (atMark r i z)) = _
  rw [ite_eq_right (by simp),Cut.factor]
  split
  · rw [Tree.Axis.multiplier,fixed_factor,fixed_factor,div_self']
  · rfl

def marking (p : Labelled m r) (i : Option (Fin m)) (z : Four.Root r) :
    Room.From (Room.home p) (Room.home p) := ⟨atMark r i z,atMark_fixed hm p i z⟩

theorem marking_scale (p : Labelled m r) (i : Option (Fin m)) (z : Four.Root r) (k : Index m) :
    (Room.transfer (marking p i z)).scale k = if k = .inl i then (angle r z).val.val else 1 := by
  let C := (Room.home p).key
  have h : Room.transfer (marking p i z) = Room.exchange (marking p i z) := by
    change Groupoid.inv (𝟙 _) ≫ Room.exchange (marking p i z) ≫ 𝟙 _ = _
    rw [Groupoid.inv_eq_inv,IsIso.inv_id,Category.comp_id,Category.id_comp]
  rw [h]
  change rescale hm C C p.proj k * (weightAt hm C (turns m r (atMark r i z)) k).val.val = _
  rw [rescale_self,one_mul,fixed_weight]
  split <;> rfl

theorem rotation_complex (X : On m r O) (i : Option (Fin m)) (z : Phase r) (k : Index m) :
    ((evaluateCurve m r).map (rotation i z X)).scale k =
      if k = .inl i then z.val.val else 1 := by
  have e := rotation_scale i z X (𝟙 O) ((roots m r).supported X) k
  refine Eq.trans (congrArg Units.val e) ?_
  split <;> rfl

theorem moves_rotation (p : Labelled m r) (i : Option (Fin m)) (z : Four.Root r) :
    (moves p p (rotation i (angle r z) (label p).point)).val = atMark r i z := by
  suffices (label p).encode (label p) (rotation i (angle r z) (label p).point) =
      marking p i z from congrArg Subtype.val this
  apply ((label p).encode_iff _ _ _).mpr
  apply RootCurve.Arrow.ext
  intro k
  change ((evaluateCurve m r).map (rotation i (angle r z) (label p).point)).scale k *
    (label p).realize.scale k =
    (label p).realize.scale k * (Room.transfer (marking p i z)).scale k
  rw [rotation_complex,marking_scale,mul_comm]

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
