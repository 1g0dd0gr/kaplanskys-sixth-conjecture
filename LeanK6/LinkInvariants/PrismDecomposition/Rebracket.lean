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

public import LeanK6.LinkInvariants.BandMoves.Whole
public import LeanK6.LinkInvariants.IsotopyDiagrams.Isotopy
public import LeanK6.LinkInvariants.ColoredTangles.Wrapper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Prism
open CategoryTheory LeanK6.Statements.Links
open Movies Bands Strands LinkApprox LinkPosition Set
open Braiding (Row cells flatten)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C D V : Type} {a b c d : Row C} {A B E F : Ends C}
    {L R h k m x z t u : ℝ} {l r f g : Lineup C} {P Q : Pattern C}

inductive Silent {C : Type} : {a b : Row C} → (a ⟶ b) → Prop
  | unit (a : Row C) : Silent (𝟙 a)

inductive Identifies {C : Type} {a b : Row C} (f : a ⟶ b) :
    {x y : Row C} → (x ⟶ y) → Prop
  | same : Identifies f f

variable {p : a ⟶ b} {q : b ⟶ c}

theorem Silent.stack (u : Silent p) (v : Silent q) : Silent (p ≫ q) := by
  cases u;cases v;rw [Category.id_comp];exact .unit _

theorem Silent.left (u : Silent p) (x : Row C) : Silent (𝟙 x ⊛ p) := by
  cases u; rw [side_both];exact .unit _

theorem Silent.around {r : c ⟶ d} (u : Silent p) (v : Silent r) (q : b ⟶ c) :
    Identifies q (p ≫ q ≫ r) := by
  cases u;cases v;rw [Category.id_comp,Category.comp_id];exact .same

theorem Identifies.left {r : c ⟶ d} (u : Identifies p r) (x : Row C) :
    Identifies (𝟙 x ⊛ p) (𝟙 x ⊛ r) := by cases u;exact .same

theorem Identifies.transport {s : Tangle C A B} {t : Tangle C E F}
    (u : Identifies p (Movies.read s)) (x : A = E) (y : B = F) (v : HEq s t) :
    Identifies p (Movies.read t) := by
  subst E F;cases v;exact u

theorem separate_silent (y : V → Ends C) (r l : List V) : Silent (Movies.read (separate y r l)) := by
  induction l with
  | nil => exact .unit _
  | cons i l ih =>
    cases l with
    | nil => exact .unit _
    | cons j l => exact Silent.stack (ih.left (flatten (y i))) (Silent.unit _)

theorem combine_silent (y : V → Ends C) (r l : List V) : Silent (Movies.read (combine y r l)) := by
  induction l with
  | nil => exact .unit _
  | cons i l ih =>
    cases l with
    | nil => exact .unit _
    | cons j l => exact Silent.stack (Silent.unit _) (ih.left (flatten (y i)))

theorem identify_left (y : V → Ends C) {r s : List V} {v : Tangle C (row y r) (row y s)}
    (u : Identifies p (Movies.read v)) (l : List V) :
    Identifies (𝟙 (flatten (row y l)) ⊛ p) (Movies.read (besideLeft y v l)) := by
  induction l with
  | nil => erw [one_side];exact u
  | cons i l ih =>
    have w := ih.left (flatten (y i))
    rw [← side_assoc,side_both] at w
    exact w

theorem surround_read (y : V → Ends C) (e : Event V)
    (p : Tangle C (block y e.move.src) (block y e.move.tgt)) :
    Identifies (Movies.extend (flatten (row y e.left)) (flatten (row y e.right))
        (Movies.read p)) (Movies.read (surround y e p)) := by
  have a := Silent.around (separate_silent y e.right e.move.src)
    (combine_silent y e.right e.move.tgt) (Movies.read p ⊛ 𝟙 (flatten (row y e.right)))
  have b : Identifies (𝟙 (flatten (row y e.left)) ⊛ (Movies.read p ⊛ 𝟙 (flatten (row y e.right))))
      (Movies.read (Tints.wrapped y e p)) :=
    identify_left y (v:=(separate y e.right e.move.src).stack
      ((p.beside (.wires _)).stack (combine y e.right e.move.tgt))) a e.left
  rw [side_id,id_side,extend_twice] at b
  exact b.transport (by simp [Event.src]) (by simp [Event.tgt]) (Tints.surround_eq ..).symm

end LeanK6.Divisibility.Prism
end

