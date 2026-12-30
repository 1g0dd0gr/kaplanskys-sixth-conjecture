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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationMark
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ProjectBaseChange
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionUnique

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

theorem has_change (hm : 2 ≤ m) (d : Data m X.unop) (D : Distance m) (v : Y ⟶ X)
    (t : space Z ⟶ curve hm (imageOf d v)) (b : Bool) (z : Z.unop) :
    Has (projectTo hm (imageOf d v) D.ne) t b z ↔
      Has (projectTo hm d D.ne) (t ≫ baseChange hm d v) b z := by
  constructor
  · rintro ⟨a,r⟩
    exact ⟨a ≫ v,((project_base_change hm d D v t a _).mp r).1⟩
  rintro ⟨f,e⟩
  let a := toBase (π hm (imageOf d v)) t
  have k : t ≫ π hm (imageOf d v) = send a := (toBase_eq _ _).symm
  have l : f = a ≫ v := by
    apply send_injective
    have w := congrArg (· ≫ proj X) e
    rw [ProjectiveLine.over,Category.assoc,project_base,Category.assoc,baseChange_base,
      ← Category.assoc,k,← send_comp] at w
    exact w.symm
  subst f
  exact ⟨a,(project_base_change hm d D v t a _).mpr ⟨e,k⟩⟩

structure Test (hm : 2 ≤ m) (d : Data m X.unop) (D : Distance m)
    (F G : curve (X:=X) hm d ⟶ line S) : Prop where
  over : F ≫ proj S = G ≫ proj S
  axis : ∀ {Y : Site} (u : space Y ⟶ curve hm d) (b : Bool) (x : Y.unop),
    Has F u b x ↔ Has (projectTo hm d D.ne) u b x
  marks : ∀ i, (i = some D.a ∨ i = some D.b ∨ i = none) →
    FamilyOf.mark hm d i ≫ F = FamilyOf.mark hm d i ≫ G
  geometric : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (t : space (spec K) ⟶ curve hm d), t ≫ F = t ≫ G

theorem Test.parallel (h : Test hm d D F G) : Parallel F G := by
  refine ⟨h.over,?_⟩
  intro a
  obtain ⟨K,_,_,_,t,e⟩ := geometric_lift (A:=curve (X:=X) hm d) a
  rw [← e]
  exact congrArg (fun u : space (spec K) ⟶ line S =>
    u.left (IsLocalRing.closedPoint K)) (h.geometric K t)

theorem Test.change (h : Test hm d D F G) (v : Y ⟶ X) :
    Test hm (imageOf d v) D (baseChange hm d v ≫ F) (baseChange hm d v ≫ G) where
  over := (h.parallel.pull _).over
  axis t b z := by
    rw [has_change,← h.axis]
    simp only [Has,Category.assoc]
  marks i hi := by
    rw [← Category.assoc,← Category.assoc,baseChange_mark,Category.assoc,Category.assoc,h.marks i hi]
  geometric K _ _ _ t := by
    rw [← Category.assoc,← Category.assoc]
    exact h.geometric _ _

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
