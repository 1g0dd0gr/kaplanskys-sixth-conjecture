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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionSystem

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

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

namespace System

variable (C : System p s)

def domain (u : space X ⟶ A) : Sieve X where
  arrows := fun {_} f => Nonempty (C.Selection (send f ≫ u))
  downward_closed := by
    rintro Y Z f ⟨a⟩ g
    rw [send_comp,Category.assoc]
    exact ⟨a.pull g⟩

theorem cover (u : space X ⟶ A) : C.domain u ∈ etaleTopology X := by
  obtain ⟨P,hP,e⟩ := C.enough u
  refine etaleTopology.superset_covering ?_ hP
  intro Y f hf
  choose x t h using e f hf
  exact ⟨⟨x,t,h⟩⟩

def selection (u : space X ⟶ A) (f : Y ⟶ X) (h : C.domain u f) :
    C.Selection (send f ≫ u) := Classical.choice h

def family (u : space X ⟶ A) : Family m X where
  domain := C.domain u
  cover := C.cover u
  data f h := (C.selection u f h).grid.data
  change f h g := (C.selection u f h).transport (C.selection u (g ≫ f) ((C.domain u).downward_closed h g)) g
    (by rw [send_comp,Category.assoc])

def motion (u : space X ⟶ A) : Motion m X where
  base := C.family u
  moving f h := (C.selection u f h).extra.moving
  change f h g := (C.selection u f h).change (C.selection u (g ≫ f) ((C.domain u).downward_closed h g)) g
    (by rw [send_comp,Category.assoc])

theorem family_pull (u : space X ⟶ A) (f : Y ⟶ X) :
    (C.family (send f ≫ u)).value = Ratios.pull f (C.family u).value := by
  apply (Family.eq_iff _ ((C.family u).restrict f)).mpr
  intro Z g h k
  exact (C.selection _ g h).rel (C.selection _ (g ≫ f) k) (by rw [send_comp,Category.assoc])

theorem motion_pull (u : space X ⟶ A) (f : Y ⟶ X) :
    (C.motion (send f ≫ u)).value = Universal.restrict f (C.motion u).value := by
  apply (Motion.eq_iff _ ((C.motion u).restrict f)).mpr
  apply (Motion.rel_iff _ _).mpr
  refine ⟨(Family.eq_iff _ ((C.family u).restrict f)).mp (C.family_pull u f),?_⟩
  intro Z g h k
  let a := C.selection (send f ≫ u) g h
  let b := C.selection u (g ≫ f) k
  exact a.extra.match_of_agree b.extra (a.agree b (by rw [send_comp,Category.assoc]))

end System

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
