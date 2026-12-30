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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberLocal
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

variable (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p)
    [Flat p] [LocallyOfFinitePresentation p] [IsProper p]
    [IsSeparated q] [LocallyOfFinitePresentation q]

theorem isIso_of_fibers (h : ∀ s : S, IsIso (fiberMap p q f e s)) : IsIso f := by
  subst p
  have : IsProper f := IsProper.of_comp f q
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_injective (injective_of_fibers rfl h)
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  exact iso_of_finite q f (fields_of_fibers rfl h)

theorem isIso_of_fields
    (h : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ S),
      IsIso (baseChange p q f e t)) : IsIso f :=
  isIso_of_fibers p q f e fun s => h (S.residueField s) (S.fromSpecResidueField s)

end LeanK6.Divisibility.RootRatios.CompareFiber
end
