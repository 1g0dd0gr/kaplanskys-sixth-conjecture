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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocEvaluate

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

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a)

omit [Fact (2 ≤ t)] [Fact (2 ≤ s)] [NeZero r] in
theorem scale_curve_comp {x y z : RootCurve n r} (u : x ⟶ y) (v : y ⟶ z) (k : Index n) :
    (u ≫ v).scale k = u.scale k * v.scale k := rfl

theorem compare_scale (X : On t r O) (Y : On s r O) (k : Index n) :
    ((rule J r).compare.hom.app (X,Y)).scale k =
      (Framed.scale ((rule J r).comparison X Y) k).val := rfl

omit [Fact (2 ≤ t)] [Fact (2 ≤ s)] [NeZero r] in
theorem scale_product {x y z : RootCurve n r} {u : x ⟶ y} {v : y ⟶ z} {w : x ⟶ z}
    (k : Index n) {p q : ℂ} (h : w = u ≫ v) (e : u.scale k = p) (b : v.scale k = q) :
    w.scale k = p * q := by rw [h,scale_curve_comp,e,b]

theorem geometric_scale (X : On t r O) (Y : On s r O) (k : Index n) :
    ((geometric J r).val.hom.app (X,Y)).scale k =
      (Framed.scale ((rule J r).comparison X Y) k).val :=
  ((geometric J r).property (X,Y) k).trans (compare_scale J X Y k)

theorem pairOut_scale {X : On t r O} {Y : On s r O} {A : RootCurve t r} {B : RootCurve s r}
    (u : (evaluateCurve t r).obj X ⟶ A) (v : (evaluateCurve s r).obj Y ⟶ B) (k : Index n) :
    (pairOut J (X:=X) (Y:=Y) u v).scale k =
      (Framed.scale ((rule J r).comparison X Y) k).val *
        (line J k).role.eval u.scale v.scale :=
  scale_product (w:=pairOut J (X:=X) (Y:=Y) u v)
    (u:=(geometric J r).val.hom.app (X,Y)) (v:=Sew.arrow J u v)
    k rfl (geometric_scale J X Y k) (Sew.arrow_scale J u v k)

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
