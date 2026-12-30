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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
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

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {x y : Pair t s r}
local notation "Q" => project J r O


theorem projected_iff (u v : input x ⟶ input y) :
    (Q).map u = (Q).map v ↔ charge v * (charge u)⁻¹ ∈ (rotations J r).relation.range := by
  constructor
  · intro e
    obtain ⟨z,h,_⟩ := torsor J (X:=(input x).1) (Y:=(input x).2)
      (X':=(input y).1) (Y':=(input y).2) u v e
    obtain ⟨w,rfl⟩ := (angle r).surjective z
    refine ⟨w,?_⟩
    rw [← h,charge_comp,action_charge,mul_inv_cancel_right]
  · rintro ⟨z,h⟩
    let a := action J (input x).1 (input x).2 (angle r z)
    have k : a ≫ u = v := by
      apply charge_inj
      rw [charge_comp,action_charge,h,inv_mul_cancel_right]
    rw [← k,CategoryTheory.Functor.map_comp,project_action,Category.id_comp]

theorem quotient_iff (u v : input x ⟶ input y) :
    (Q).map u = (Q).map v ↔ (rotations J r).clutch (charge u) =
      (rotations J r).clutch (charge v) := by
  refine (projected_iff J u v).trans ?_
  have h : (rotations J r).clutch (charge v * (charge u)⁻¹) = 1 ↔
      charge v * (charge u)⁻¹ ∈ (rotations J r).relation.range :=
    QuotientGroup.eq_one_iff _
  rw [← h,map_mul,map_inv,mul_inv_eq_one,eq_comm]

def preimage (u : output J x ⟶ output J y) : input x ⟶ input y :=
  (complex_onto J (input x) (input y) u).choose

theorem preimage_eq (u : output J x ⟶ output J y) : (Q).map (preimage J u) = u :=
  (complex_onto J (input x) (input y) u).choose_spec

def classify (u : output J x ⟶ output J y) : (rotations J r).Glued :=
  (rotations J r).clutch (charge (preimage J u))

theorem classify_map (u : input x ⟶ input y) :
    classify J ((Q).map u) = (rotations J r).clutch (charge u) :=
  (quotient_iff J _ u).mp (preimage_eq J _)

theorem classify_mem (u : output J x ⟶ output J y) :
    jointAction J ht hs r (classify J u) y = x := by
  rw [classify,action_clutch]
  exact charge_mem _

theorem classify_injective (x y : Pair t s r) :
    Function.Injective (fun u : output J x ⟶ output J y => classify J u) := by
  intro u v e
  exact (preimage_eq J u).symm.trans (((quotient_iff J (preimage J u) (preimage J v)).mpr e).trans
    (preimage_eq J v))

theorem classify_onto (x y : Pair t s r) (a : (rotations J r).Glued)
    (e : jointAction J ht hs r a y = x) : ∃ u : output J x ⟶ output J y, classify J u = a := by
  obtain ⟨g,rfl⟩ := (rotations J r).clutch_onto a
  have h : movePair t s r g y = x := (action_clutch J ht hs g y).symm.trans e
  exact ⟨(Q).map (travel g h),(classify_map J _).trans (congrArg _ (charge_of g h))⟩

theorem classify_id (x : Pair t s r) : classify J (𝟙 (output J x)) = 1 := by
  have h := classify_map J (𝟙 (input x))
  rw [CategoryTheory.Functor.map_id,charge_id,map_one] at h
  exact h

theorem classify_comp {z : Pair t s r} (u : output J x ⟶ output J y)
    (v : output J y ⟶ output J z) :
    classify J (u ≫ v) = classify J u * classify J v := by
  obtain ⟨p,rfl⟩ := complex_onto J (input x) (input y) u
  obtain ⟨q,rfl⟩ := complex_onto J (input y) (input z) v
  rw [← CategoryTheory.Functor.map_comp,classify_map,classify_map,classify_map,charge_comp,map_mul]

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
