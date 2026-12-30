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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsPointedComparison
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionTheorem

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


namespace LocalModels
open OrdinaryFamily

variable {m : ℕ} (hm : 2 ≤ m)

def moduli : OrdinaryFamily hm ≌ Over (M m) := equivalence (projection_unique hm)

theorem moduli_over : (moduli hm).functor ⋙ Over.forget (M m) = toBase hm :=
  equivalence_base (projection_unique hm)

theorem inverse_over : (moduli hm).inverse ⋙ toBase hm = Over.forget (M m) :=
  restore_base (projection_unique hm)

theorem counit_classifier (x : Over (M m)) :
    ((moduli hm).inverse.obj x).classifier (projection_unique hm) = x.hom := by
  have h := Over.w ((moduli hm).counitIso.hom.app x)
  exact h.symm.trans (Category.id_comp x.hom)

end LocalModels


end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
