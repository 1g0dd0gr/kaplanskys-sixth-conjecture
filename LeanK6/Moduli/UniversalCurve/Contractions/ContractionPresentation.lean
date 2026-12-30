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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCommon
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionComponents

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

open AlgebraicGeometry

def evaluateMark (R : Type) [CommRing R] [Algebra X.unop R] (i : R →ₐ[X.unop] X.unop) :
    X ⟶ relativeSpec X R :=
  evaluate X R (𝟙 X) { __ := i.toRingHom, commutes' := fun x => i.commutes x }

def overlapMap (R S : Type) [CommRing R] [CommRing S]
    [Algebra X.unop R] [Algebra X.unop S] (w : R →ₐ[X.unop] S) :
    relativeSpec X S ⟶ relativeSpec X R :=
  let z := w.toRingHom
  let e : ∀ a, z (algebraMap X.unop R a) = algebraMap X.unop S a := w.commutes
  Models.evaluate X R (structureArrow X S) (by
    let ι := algebraMap X.unop S
    letI : Algebra X.unop S := ι.toAlgebra
    exact (show R →ₐ[X.unop] S from { __ := z, commutes' := e }))

theorem evaluateMark_base (R : Type) [CommRing R] [Algebra X.unop R]
    (i : R →ₐ[X.unop] X.unop) : evaluateMark R i ≫ structureArrow X R = 𝟙 X :=
  evaluate_base _ _ _ _

structure Presentation (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) (X : Site) where
  base : space X ⟶ B
  patch : Patch m X.unop
  pole : patch.Needle
  near : space (relativeSpec X patch.U) ⟶ A
  away : space (relativeSpec X patch.V) ⟶ A
  near_over : near ≫ p = send (structureArrow X patch.U) ≫ base
  away_over : away ≫ p = send (structureArrow X patch.V) ≫ base
  overlap : send (overlapMap _ _ patch.l) ≫ near = send (overlapMap _ _ patch.r) ≫ away
  marks : ∀ i, send (evaluateMark _ (patch.marks i)) ≫ away = base ≫ s i

namespace Presentation

variable (L : Presentation p s X)

abbrev Point := Evaluation X.unop L.patch.U L.patch.V

def projection : L.Point → (space X ⟶ A)
  | .inl i => send (evaluateMark _ i) ≫ L.near
  | .inr i => send (evaluateMark _ i) ≫ L.away

theorem over (t : L.Point) : L.projection t ≫ p = L.base := by
  cases t with
  | inl i =>
    rw [projection,Category.assoc,L.near_over,← Category.assoc,← send_comp,
      evaluateMark_base]
    change (algSpec (CommRingCat.of ℂ)).map (𝟙 X) ≫ L.base = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
  | inr i =>
    rw [projection,Category.assoc,L.away_over,← Category.assoc,← send_comp,
      evaluateMark_base]
    change (algSpec (CommRingCat.of ℂ)).map (𝟙 X) ≫ L.base = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]

def atPoint (t : L.Point) : Patch m X.unop := { L.patch with point := t }

theorem at_mark (i : Option (Fin m)) :
    L.projection (.inr (L.patch.marks i)) = L.base ≫ s i := L.marks i

end Presentation

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
