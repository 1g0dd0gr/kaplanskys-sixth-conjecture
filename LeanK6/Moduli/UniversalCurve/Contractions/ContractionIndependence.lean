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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionNaturality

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

theorem comparison_ext (R Q : Comparison m p)
    (h : ∀ {X : Site} (u : space X ⟶ B), R.base u = Q.base u)
    (e : ∀ {X : Site} (u : space X ⟶ A), R.moving u = Q.moving u) :
    R = Q := by
  cases R
  cases Q
  exact Comparison.mk.injEq .. |>.mpr
    ⟨funext fun _ => funext fun u => h u,funext fun _ => funext fun u => e u⟩

namespace Geometric

variable {C D E : Geometric p s}

theorem common_of_subset
    (h : ∀ {X : Site} (L : Presentation p s X), C.allowed L → E.allowed L)
    (k : ∀ {X : Site} (L : Presentation p s X), D.allowed L → E.allowed L) :
    C.CommonRefinement D (𝟙 A) := by
  intro X Y Z L H t u f g hL hH e
  rw [Category.comp_id] at e
  exact E.refinable L H t u f g (h L hL) (k H hH) e

theorem independent (h : C.CommonRefinement D (𝟙 A)) : C.comparison = D.comparison := by
  apply comparison_ext
  · intro X u
    have e := System.Compatible.base (C:=C.system) (C':=D.system) (a:=𝟙 A) (b:=𝟙 B)
      h.compatible (by rw [Category.comp_id,Category.id_comp]) u
    rw [Category.comp_id] at e
    exact e
  · intro X u
    have e := System.Compatible.moving (C:=C.system) (C':=D.system) (a:=𝟙 A) h.compatible u
    rw [Category.comp_id] at e
    exact e

theorem classifier_eq (hm : 2 ≤ m) (h : C.CommonRefinement D (𝟙 A)) :
    C.comparison.classifier hm = D.comparison.classifier hm := by
  rw [independent h]

end Geometric

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
