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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationVelocity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

open FamilyOf
variable {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop} {D : Distance m}
variable {F G : curve (X:=X) hm d ⟶ line S}

variable [IsLocalRing X.unop] {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable (k : Test hm d D F G) (q : Direction (π hm d) F G)
  (v : spec K ⟶ X) (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0)

local instance : Flat (π (X:=X) hm d).left := FamilyOf.flat hm d

namespace Test

theorem zero_mark (i : Option (Fin m)) (l : i = some D.a ∨ i = some D.b ∨ i = none)
    (b : Bool) (x : K) (e : FamilyOf.mark (X:=spec K) hm (imageOf d v) i ≫
      projectTo hm (imageOf d v) D.ne = (ofPair (𝟙 (spec K)) (Universal.parameter b x)).val) :
    (k.velocity q v h).value (𝟙 _) _ b x e = 0 := by
  let t := FamilyOf.mark (X:=spec K) hm (imageOf d v) i
  have r := k.has_point v (𝟙 _) t b x e
  have a := above_change (hm:=hm) (d:=d) v h t
  have s := baseChange_mark hm d v i
  have a' : Above (π hm d) (send v ≫ FamilyOf.mark hm d i) := by rw [← s];exact a
  have r' : Has F (send v ≫ FamilyOf.mark hm d i) b x := by rw [← s];exact r
  exact (k.congr_rate q (i:=a) (a:=r) s).trans
    (q.at_mark k.parallel v _ (Pull.mark_base hm _ i) h a' r' (k.marks i l))

theorem vanishes (u : space (spec K) ⟶ curve hm (imageOf d v)) (b : Bool) (z : K)
    (e : u ≫ projectTo hm (imageOf d v) D.ne = (ofPair (𝟙 _) (Universal.parameter b z)).val) :
    (k.velocity q v h).value (𝟙 _) u b z e = 0 :=
  Velocity.vanish hm (imageOf d v) D (k.velocity q v h) (k.zero_mark q v h) u b z e

end Test

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
