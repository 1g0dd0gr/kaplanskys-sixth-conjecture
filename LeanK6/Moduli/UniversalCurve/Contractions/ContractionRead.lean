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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionComparison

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

namespace System.Selection

variable {C : System p s} {u : space X ⟶ A} (a : C.Selection u)

theorem family_eq : (C.family u).value = global a.grid.data := by
  apply (Family.eq_iff _ (Family.single a.grid.data)).mpr
  intro Y f h k
  exact (a.transport (C.selection _ _ h) f rfl).symm

theorem moving_eq : C.comparison.moving u = (Motion.ofData a.extra.moving).value := by
  apply (Motion.eq_iff (C.motion u) _).mpr
  apply (Motion.rel_iff _ _).mpr
  refine ⟨(Family.eq_iff _ (Family.single a.grid.data)).mp a.family_eq,?_⟩
  intro Y f h k
  exact (a.change (C.selection _ _ h) f rfl).symm

theorem base_eq : C.comparison.base (u ≫ p) = global a.grid.data :=
  (C.comparison.forget u).symm.trans a.family_eq

theorem section_eq {v : space X ⟶ B}
    (e : v = u ≫ p) : C.comparison.base v = global a.grid.data := by
  rw [e,a.base_eq]

end System.Selection

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
