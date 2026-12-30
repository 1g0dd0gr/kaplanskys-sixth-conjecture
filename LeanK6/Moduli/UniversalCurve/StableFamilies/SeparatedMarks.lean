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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Along
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

theorem closed_of_section {p : A ⟶ B} [IsSeparated p.left]
    (u : B ⟶ A) (e : u ≫ p = 𝟙 _) : IsClosedImmersion u.left := by
  have : IsClosedImmersion (u.left ≫ p.left) := by
    rw [show u.left ≫ p.left = 𝟙 _ from congrArg (fun f : B ⟶ B => f.left) e]
    infer_instance
  exact IsClosedImmersion.of_comp _ p.left

theorem disjoint_of_sections {p : A ⟶ B} {u v : B ⟶ A}
    (a : u ≫ p = 𝟙 _) (b : v ≫ p = 𝟙 _)
    (e : ∀ {Y : Site} [Nontrivial Y.unop] (f : space Y ⟶ B), f ≫ u ≠ f ≫ v) :
    Disjoint (Set.range u.left) (Set.range v.left) := by
  rw [← Scheme.isEmpty_pullback_iff]
  constructor
  intro z
  let L := Limits.pullback u.left v.left
  let r := pullback.fst u.left v.left
  let s := pullback.snd u.left v.left
  have h : r ≫ u.left = s ≫ v.left := pullback.condition
  have k : r = s := by
    have w := congrArg (· ≫ p.left) h
    rwa [Category.assoc,Category.assoc,
      show u.left ≫ p.left = 𝟙 _ from congrArg (fun f : B ⟶ B => f.left) a,
      show v.left ≫ p.left = 𝟙 _ from congrArg (fun f : B ⟶ B => f.left) b,
      Category.comp_id,Category.comp_id] at w
  rw [← k] at h
  let m := L.fromSpecResidueField z ≫ r
  have : Nontrivial (asSite (A:=B) m).unop := inferInstanceAs (Nontrivial (L.residueField z))
  apply e (overSite (A:=B) m)
  apply over_ext
  change (L.fromSpecResidueField z ≫ r) ≫ u.left = (L.fromSpecResidueField z ≫ r) ≫ v.left
  rw [Category.assoc,Category.assoc,h]

namespace Pull
variable {m : ℕ} (hm : 2 ≤ m) (x : A ⟶ M m) (i j : Option (Fin m))

theorem mark_closed : IsClosedImmersion (mark hm x i).left := by
  have := proper hm x
  exact closed_of_section _ (mark_base hm x i)

theorem mark_disjoint (h : i ≠ j) :
    Disjoint (Set.range (mark hm x i).left) (Set.range (mark hm x j).left) := by
  apply disjoint_of_sections (mark_base hm x i) (mark_base hm x j)
  intro Y _ f k
  exact h (marks_distinct hm x f k)

end Pull

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
