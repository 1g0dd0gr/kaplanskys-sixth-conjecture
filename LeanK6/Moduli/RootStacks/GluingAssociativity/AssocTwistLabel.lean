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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocTwistValue
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 85000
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

open Framed Moduli Moduli.Grafted Sew Sew.Band

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)


theorem Reading.rotate (x : Reading m r) (i : Option (Fin m)) (z : Four.Root r) :
    (x.encode x (rotation i (angle r z) x.point)).val = atMark r i z := by
  let y := label x.room.label
  let u : x.point ⟶ y.point := (x.encode y).symm ⟨1,one_smul _ _⟩
  have h : (x.encode y u).val = 1 :=
    congrArg Subtype.val ((x.encode y).apply_symm_apply _)
  have b := Reading.encode_comp (b:=x) (c:=x) (d:=y) (rotation i (angle r z) x.point) u
  rw [rotation_nat,Reading.encode_comp (c:=y),h,one_mul,mul_one] at b
  exact b.symm.trans (moves_rotation _ i z)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (J : Join t s n a)


theorem twist_code (x : Reading t r) (y : Reading s r) (z : Four.Root r) :
    ((sewn J x y).encode (sewn J x y) (twist J x.point y.point (angle r z))).val =
      joint J r (atMark r (some ⟨a,J.mark⟩) z,1) := by
  unfold twist
  rw [sewn_commutes J (x:=x) (x':=x) (y:=y) (y':=y)]
  change joint J r ((x.encode x (rotation _ _ x.point)).val,(y.encode y (𝟙 y.point)).val) = _
  rw [x.rotate,y.encode_id]

theorem twist_power (x : Reading t r) (y : Reading s r) (z : Phase r) :
    ∃ j : ℤ, ((sewn J x y).encode (sewn J x y) (twist J x.point y.point z)).val =
      geo r n a (a+s) ^ j := by
  obtain ⟨w,rfl⟩ := (angle r).surjective z
  obtain ⟨j,rfl⟩ := root_exists w
  refine ⟨j,?_⟩
  rw [twist_code,map_zpow,atMark_finite,clutchHom_mk,map_one,mul_one,map_zpow,
    clutch_node J.sum J.mark J.one,inner_geo J.sum J.mark J.one le_rfl,Nat.add_zero]

theorem ambiguity_power (x : Reading t r) (y : Reading s r) (b : Reading n r)
    (u v : b.point ⟶ (sewn J x y).point) (h : fixedOutside J (inv u ≫ v)) :
    ∃ j : ℤ, (b.encode (sewn J x y) v).val =
      (b.encode (sewn J x y) u).val * geo r n a (a+s) ^ j := by
  obtain ⟨z,e,_⟩ := ambiguity J (X:=x.point) (Y:=y.point) u v h
  obtain ⟨j,w⟩ := twist_power J x y z
  exact ⟨j,(congrArg (fun p => (b.encode (sewn J x y) p).val) e).symm.trans
    ((Reading.encode_comp (b:=b) (c:=sewn J x y) (d:=sewn J x y) u
      (twist J x.point y.point z)).trans (congrArg (_ * ·) w))⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
