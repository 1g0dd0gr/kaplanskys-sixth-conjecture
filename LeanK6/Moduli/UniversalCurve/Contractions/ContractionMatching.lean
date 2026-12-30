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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCompatibility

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
variable {C : System p s} {C' : System p' s'}

theorem Axis.linked_of_agree {R : Type} [CommRing R] {D : Distance m}
    {x y : Axis R D} {w v : Homogeneous R}
    (h : ∀ i, (x.val i).Agree (y.val i)) (e : w.Agree v) : x.Linked y w v := by
  let P : Form R := ⟨0,1,-1,0⟩
  have g {a b : Homogeneous R} (l : a.Agree b) : P.eval a b = 0 := by
    rw [Homogeneous.Agree] at l
    dsimp only [P,Form.eval]
    linear_combination l
  exact ⟨P,⟨0,1,0,0,by simp [P]⟩,fun i => g (h i),g e⟩

namespace System.Selection

variable {u : space X ⟶ A} {v : space X ⟶ A'} (a : C.Selection u) (b : C'.Selection v)

theorem matching (h : C.comparison.moving u = C'.comparison.moving v)
    (D : Distance m) :
    (∀ i, ((a.axis D).val i).Agree ((b.axis D).val i)) ∧ (a.val D).Agree (b.val D) := by
  obtain ⟨hd,ht⟩ := (represent_iff (S:=X) a.extra.moving b.extra.moving).mp
    (a.moving_eq.symm.trans (h.trans b.moving_eq))
  constructor
  · intro i
    cases i with
    | none =>
      exact ((Homogeneous.agree_infinity _).mpr (a.axis D).apex).trans
        ((Homogeneous.agree_infinity _).mpr (b.axis D).apex).symm
    | some k =>
      have e := hd D.a k D.b
      simp only [Grid.data,Grid.point_of_ne _ D.ne] at e
      exact e
  have e := ht D.ne
  simp only [Grid.Extra.moving,Grid.Extra.point_of_ne _ D.ne] at e
  exact e

include a b in
theorem linked_of_moving (h : C.comparison.moving u = C'.comparison.moving v)
    {D : Distance m} {x y : Axis X.unop D} {w z : Homogeneous X.unop}
    (hx : C.allows u x w) (hy : C'.allows v y z) : x.Linked y w z := by
  obtain ⟨hd,ht⟩ := a.matching b h D
  have l := C.linked hx (a.ok D)
  have r := C'.linked (b.ok D) hy
  exact Axis.linked_of_agree
    (fun i => (l.relation.unique i).trans ((hd i).trans (r.relation.unique i)))
    (l.unique.trans (ht.trans r.unique))

end System.Selection

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
