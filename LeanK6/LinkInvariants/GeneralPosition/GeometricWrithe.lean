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
public import LeanK6.LinkInvariants.GeneralPosition.CorrectionWrithe

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links
open scoped Classical

variable {C : Type} {a b a' b' : Ends C} {σ : Equiv.Perm V} {x y z : V → ℝ}
  {s t : List V} {color : V → C} {es : List (Event V)} {m : Move V}

def edgeSign (σ : Equiv.Perm V) (y : V → ℝ) (P : V → Bool) (i : V) : ℤ :=
  if P i then (if up σ y i then 1 else -1) else 0

def crossingSign (σ : Equiv.Perm V) (y : V → ℝ) (P : V → Bool) : Move V → ℤ
  | .cross i j true => edgeSign σ y P i * edgeSign σ y P j
  | .cross i j false => -(edgeSign σ y P i * edgeSign σ y P j)
  | .birth .. | .death .. | .pass .. => 0

def scanWrithe (σ : Equiv.Perm V) (y : V → ℝ) (P : V → Bool) (es : List (Event V)) : ℤ :=
  (es.map (fun e => crossingSign σ y P e.move)).sum

private theorem double_mpr {A B D : Type} {e : A = B} {f : B = D} {d : D} :
    HEq (e.mpr (f.mpr d)) d := by
  subst A
  subst B
  rfl

private theorem zero_of_heq (P : C → Bool) {f : Tangle C a b} (g : Tangle C a' b')
    (ha : a = a') (hb : b = b') (eq : HEq f g) (hg : writhe P g = 0) : writhe P f = 0 := by
  subst a'
  subst b'
  rw [eq_of_heq eq,hg]

theorem Primitive.writhe_eq {p} (A : Primitive σ y color m p) (P : C → Bool) :
    writhe P p = crossingSign σ y (P ∘ color) m := by
  cases A with
  | cup v i j _ hc ho =>
    refine zero_of_heq P (.cup (color i) (up σ y i)) rfl ?_ ?_ rfl
    · change (Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j)) = _
      rw [← hc,ho]
    · unfold drawCup
      exact double_mpr
  | cap v i j _ hc ho =>
    refine zero_of_heq P (.cap (color j) (up σ y j)) ?_ rfl ?_ rfl
    · change (Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j)) = _
      rw [hc,ho]
    · unfold drawCap
      exact double_mpr
  | straight v i j _ hc ho =>
    refine zero_of_heq P (.wires (.strand (color i) (up σ y i))) rfl ?_ ?_ rfl
    · change (Ends.strand (color j) (up σ y j)) = _
      rw [← hc,← ho]
    · unfold drawPass
      exact double_mpr
  | over | under => rfl

theorem Realizes.writhe_eq {p} (A : Realizes σ x y z color es s t p) (P : C → Bool) :
    writhe P p = scanWrithe σ y (P ∘ color) es := by
  induction A with
  | wires => rfl
  | step e _ act _ ih =>
    rw [writhe,writhe_surround,act.writhe_eq,ih]
    simp [scanWrithe]

variable [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
  (hc : ∀ i, color (σ i) = color i)

theorem geometric_writhe (T : Trace σ x y z es) (P : C → Bool) :
    framedWrithe P (framedDiagram r s z hc) = scanWrithe σ y (P ∘ color) es :=
  (diagram_realizes r s hc T).writhe_eq P

theorem geometric_correction (T : Trace σ x y z es) {mark : C → V}
    (h : Function.RightInverse mark color) (w : C → ℤ) (c : C) :
    colorWrithe c (correctedLink r s z hc (marked color mark w)) =
      scanWrithe σ y (fun i => decide (color i = c)) es + w c := by
  rw [prescribed_writhe r s z hc h]
  exact congrArg (· + w c) (geometric_writhe r s z hc T (fun j => decide (j = c)))

end LeanK6.Divisibility.LinkPosition
end

