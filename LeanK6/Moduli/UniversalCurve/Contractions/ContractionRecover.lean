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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionUniversal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {m : ℕ} {X Y Z : Site} {D E : Distance m}
namespace FromData
variable (hm : 2 ≤ m)

variable (u : space X ⟶ Models.C m) {d : Data m X.unop} (p : Data.Moving d)

def selection (e : sections hm X u = represent p) : (system hm).Selection u where
  axis := axis d
  val := coordinate p
  ok _ := ⟨d,p,e,rfl,rfl⟩

theorem selection_rel (e : sections hm X u = represent p) :
    (selection hm u p e).grid.data.Rel d := by
  intro i k j
  simp only [Grid.data]
  by_cases h : i = j
  · simp only [h,Grid.point_self,Homogeneous.affine,d.diag,zero_mul]
  rw [Grid.point_of_ne _ h]
  rfl

theorem selection_match (e : sections hm X u = represent p) :
    (selection hm u p e).extra.moving.Match p := by
  intro i j h
  simp only [Grid.Extra.moving,Grid.Extra.point_of_ne _ h]
  rfl

theorem read_moving (e : sections hm X u = represent p) :
    (system hm).comparison.moving u = represent p :=
  (selection hm u p e).moving_eq.trans ((represent_iff _ _).mpr
    ⟨selection_rel hm u p e,selection_match hm u p e⟩)

theorem moving_eq : (system hm).comparison.moving u = sections hm X u := by
  obtain ⟨F,e⟩ := Quotient.exists_rep (sections hm X u)
  change F.value = _ at e
  apply (oneMore m X).injective
  apply Ratios.separated F.base.cover
  intro Y f h
  rw [← oneMore_restrict,← oneMore_restrict,← (system hm).comparison.moving_pull,
    ← Models.natural]
  have g : sections hm Y (send f ≫ u) = represent (F.moving f h) := by
    rw [Models.natural,← e,local_value F f h]
  exact congrArg (oneMore m Y) ((read_moving hm _ _ g).trans g.symm)

theorem base_eq (v : space X ⟶ Models.M m) :
    (system hm).comparison.base v = Models.classify hm X v := by
  have e := (system hm).comparison.forget (v ≫ Models.marking hm none)
  rw [moving_eq,Models.marked,mark_projects,Category.assoc,Models.isSection,
    Category.comp_id] at e
  exact e.symm

theorem marked : (system hm).comparison.Marked (Models.marking hm) :=
  (system hm).marked (Models.isSection hm none)

end FromData

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
