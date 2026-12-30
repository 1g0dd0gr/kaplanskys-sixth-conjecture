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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionDescent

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

theorem family_mark (u : space X ⟶ A) (i : Option (Fin m)) :
    (C.family (u ≫ p ≫ s i)).Rel (C.family u) := by
  intro Y f h k
  let a := C.selection (u ≫ p ≫ s i) f h
  let b := C.selection u f k
  exact a.rel (b.mark i) (by rw [Category.assoc])

theorem motion_mark (u : space X ⟶ A) (i : Option (Fin m)) :
    (C.motion (u ≫ p ≫ s i)).value = Universal.mark i (C.family u).value := by
  apply (Motion.eq_iff _ (Motion.marked (C.family u) i)).mpr
  apply (Motion.rel_iff _ _).mpr
  refine ⟨C.family_mark u i,?_⟩
  intro Y f h k
  let a := C.selection (u ≫ p ≫ s i) f h
  let b := C.selection u f k
  exact a.extra.marked i b.grid (a.agree (b.mark i) (by rw [Category.assoc]))

def comparison : Comparison m p where
  base u := (C.family (u ≫ s none)).value
  moving u := (C.motion u).value
  base_pull u f := by rw [Category.assoc,C.family_pull]
  moving_pull u f := C.motion_pull u f
  forget u := by
    rw [Category.assoc]
    exact ((Family.eq_iff _ _).mpr (C.family_mark u none)).symm

theorem marked (h : s none ≫ p = 𝟙 B) : C.comparison.Marked s := by
  intro i X u
  have g := C.motion_mark (u ≫ s none) i
  rw [Category.assoc,← Category.assoc (s none),h,Category.id_comp] at g
  exact g

end System

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
