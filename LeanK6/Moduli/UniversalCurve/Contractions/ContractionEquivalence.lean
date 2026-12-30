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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionMatching
public import LeanK6.Moduli.UniversalCurve.Deformations.CompareMap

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

variable {A' B' : SchemeOver} {p' : A' ⟶ B'} {s' : Option (Fin m) → (B' ⟶ A')}

namespace System

theorem compatible_iff (C : System p s) (C' : System p' s') (a : A ⟶ A') :
    C.Compatible C' a ↔ ∀ {X : Site} (u : space X ⟶ A),
      C.comparison.moving u = C'.comparison.moving (u ≫ a) := by
  constructor
  · intro h X u
    exact h.moving u
  intro h X u D x y w z hx hy i j e
  apply Frame.Transport.unique_scalar
    (etaleTopology.intersection_covering (C.cover u) (C'.cover (u ≫ a)))
  intro Y f hf
  apply e f.unop.hom.toRingHom
  have g : C.comparison.moving (send f ≫ u) = C'.comparison.moving (send f ≫ u ≫ a) := by
    rw [h,Category.assoc]
  exact (C.selection u f hf.1).linked_of_moving (C'.selection (u ≫ a) f hf.2) g
    (C.pull hx f) (C'.pull hy f)

theorem compatible_universal (C : System p s) (C' : System p' s')
    (hm : 2 ≤ m) (a : A ⟶ A') :
    C.Compatible C' a ↔ C.comparison.universal hm = a ≫ C'.comparison.universal hm := by
  rw [compatible_iff]
  constructor
  · intro h
    apply Models.over_test
    intro X u
    apply (Models.sections hm X).injective
    rw [← Category.assoc u a,C.comparison.moving_test,C'.comparison.moving_test,h]
  intro h X u
  rw [← C.comparison.moving_test hm,← C'.comparison.moving_test hm,h,Category.assoc]

end System

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
