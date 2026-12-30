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

public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveCharts

@[expose] public section

/-!
# Projectivity over the ground field

We use projective space defined by the standard grading on the polynomial
ring in a finite family of variables. Its map to the field is induced by
the identification of constants with homogeneous polynomials of degree zero.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

def HasProjectiveEmbedding {k : Type} [Field k] {Z : Scheme.{0}}
    (π : Z ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ I : Type, Finite I ∧ ∃ e : Z ⟶ Proj (grading I k),
    IsClosedImmersion e ∧ e ≫ projectiveBase I k = π

end ResolutionCharts
end
