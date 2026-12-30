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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.NodeAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

structure AffineOpen (R : Type) [CommRing R] where
  Source : Type
  [ring : CommRing Source]
  [algebra : Algebra R Source]
  free : Module.Free R Source
  fp : Algebra.FinitePresentation R Source
  key : Source

namespace AffineOpen

attribute [instance] ring algebra

variable (P : AffineOpen R)

abbrev Coordinate := Localization.Away P.key

theorem flat : Module.Flat R P.Coordinate := by
  let := P.free
  exact Localization.flat _ _

theorem presented : Algebra.FinitePresentation R P.Coordinate := by
  let := P.fp
  exact Algebra.FinitePresentation.trans R P.Source _

variable [Algebra R B]

def restriction (f : P.Coordinate →ₐ[R] B) : P.Source →ₐ[R] B :=
  f.comp (Algebra.algHom R P.Source P.Coordinate)

theorem unit (f : P.Coordinate →ₐ[R] B) : IsUnit (P.restriction f P.key) :=
  (IsLocalization.Away.algebraMap_isUnit (S:=P.Coordinate) P.key).map f

def extend (f : P.Source →ₐ[R] B) (hf : IsUnit (f P.key)) : P.Coordinate →ₐ[R] B :=
  IsLocalization.Away.liftAlgHom P.key hf

theorem restrict_extend (f : P.Source →ₐ[R] B) (hf : IsUnit (f P.key)) :
    P.restriction (P.extend f hf) = f := by
  ext x
  exact IsLocalization.Away.lift_eq (S:=P.Coordinate) P.key (g:=f.toRingHom) hf x

theorem ext {f g : P.Coordinate →ₐ[R] B}
    (e : P.restriction f = P.restriction g) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers P.key) e

def property : (P.Coordinate →ₐ[R] B) ≃ {f : P.Source →ₐ[R] B // IsUnit (f P.key)} where
  toFun f := ⟨P.restriction f,P.unit f⟩
  invFun f := P.extend f.val f.property
  left_inv _ := P.ext (P.restrict_extend _ _)
  right_inv _ := Subtype.ext (P.restrict_extend _ _)

end AffineOpen

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
