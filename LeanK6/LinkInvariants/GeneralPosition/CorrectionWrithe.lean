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
public import LeanK6.LinkInvariants.GeneralPosition.Writhe
public import LeanK6.LinkInvariants.GeneralPosition.EdgeCorrections

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links
open scoped Classical

variable {C : Type} {a b : Ends C} {σ : Equiv.Perm V} {x y z : V → ℝ}
  {s t : List V} {color : V → C} {k : V → ℤ} {es : List (Event V)}
  {log : List (V × Bool)}

theorem writhe_separate (P : C → Bool) (F : V → Ends C) (r m : List V) :
    writhe P (separate F r m) = 0 := by
  induction m using block.induct <;> simp_all [separate,writhe]

theorem writhe_combine (P : C → Bool) (F : V → Ends C) (r m : List V) :
    writhe P (combine F r m) = 0 := by
  induction m using block.induct <;> simp_all [combine,writhe]

theorem writhe_besideLeft (P : C → Bool) (F : V → Ends C)
    (p : Tangle C (row F s) (row F t)) (left : List V) :
    writhe P (besideLeft F p left) = writhe P p := by
  induction left <;> simp_all [besideLeft,writhe]

theorem writhe_rebracket (P : C → Bool) {a' b' : Ends C} (ha : a = a') (hb : b = b')
    (p : Tangle C a' b')
    (e : Tangle C a b = Tangle C a' b) (f : Tangle C a' b = Tangle C a' b') :
    writhe P (e.mpr (f.mpr p)) = writhe P p := by
  subst a'
  subst b'
  rfl

theorem writhe_surround (P : C → Bool) (F : V → Ends C) (e : Event V)
    (p : Tangle C (block F e.move.src) (block F e.move.tgt)) :
    writhe P (surround F e p) = writhe P p := by
  let t := besideLeft F
    ((separate F e.right e.move.src).stack
      ((p.beside (.wires (row F e.right))).stack (combine F e.right e.move.tgt))) e.left
  refine (writhe_rebracket P (congrArg (row F) (List.append_assoc e.left e.move.src e.right))
    (congrArg (row F) (List.append_assoc e.left e.move.tgt e.right)) t
    (by rw [List.append_assoc]) (by rw [List.append_assoc])).trans ?_
  simp [t,writhe_besideLeft,writhe,writhe_separate,writhe_combine]

def logWrithe (P : C → Bool) (color : V → C) (log : List (V × Bool)) : ℤ :=
  winding ((log.filter (fun p => P (color p.1))).map Prod.snd)

theorem logWrithe_append (P : C → Bool) (color : V → C) (l m : List (V × Bool)) :
    logWrithe P color (l ++ m) = logWrithe P color l + logWrithe P color m := by
  simp [logWrithe,winding]

theorem logWrithe_edge (P : C → Bool) (color : V → C) (i : V) (l : List Bool) :
    logWrithe P color (l.map (Prod.mk i)) = if P (color i) then winding l else 0 := by
  induction l with
  | nil => simp [logWrithe,winding]
  | cons a l ih =>
    change logWrithe P color ([(i,a)] ++ l.map (Prod.mk i)) = _
    rw [logWrithe_append,ih]
    cases h : P (color i) <;> simp [logWrithe,winding,h]

theorem writhe_decorate (P : C → Bool) (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (k : V → ℤ) (m : Move V) :
    writhe P (decorate (label σ y color) k m).wires =
      logWrithe P color (decorate (label σ y color) k m).log := by
  cases m with
  | birth | pass =>
    simp [decorate,writhe,label,writhe_curlWord,edgeLog,logWrithe_append,logWrithe_edge]
    exact writhe_curlWord _ _ _ _
  | death | cross => rfl

theorem writhe_adjusted (P : C → Bool) (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (k : V → ℤ) (m : Move V)
    (p : Tangle C (block (label σ y color) m.src) (block (label σ y color) m.tgt)) :
    writhe P (adjusted (label σ y color) k m p) =
      writhe P p + logWrithe P color (decorate (label σ y color) k m).log := by
  unfold adjusted
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    simp [logWrithe,winding]
  · rw [writhe,writhe_decorate]

theorem Twisted.writhe_eq {p q} (A : Twisted σ x y z color k es s t p log)
    (B : Realizes σ x y z color es s t q) (P : C → Bool) :
    writhe P p = writhe P q + logWrithe P color log := by
  induction A with
  | wires =>
    cases B
    simp [logWrithe,winding]
  | step e _ act _ ih =>
    cases B with
    | step _ _ act' rest =>
      rw [act.unique act',writhe,writhe,writhe_surround,writhe_surround,
        writhe_adjusted,ih rest,logWrithe_append]
      ring

variable [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
  (hc : ∀ i, color (σ i) = color i)

theorem correction_writhe (P : C → Bool) (k : V → ℤ) :
    writhe P (correctedDiagram r s z hc k) =
      writhe P (diagram r s z hc) + logWrithe P color (correctionRecord r s z hc k) := by
  obtain ⟨es,T⟩ := scan r s z
  exact (corrected_realizes r s z hc k T).writhe_eq (diagram_realizes r s hc T) P

def colorWrithe (c : C) : FramedLink C → ℤ := framedWrithe (fun j => decide (j = c))

theorem color_writhe_change (c : C) (k : V → ℤ) :
    colorWrithe c (correctedLink r s z hc k) = colorWrithe c (framedDiagram r s z hc) +
      winding (onComponent color c (correctionRecord r s z hc k)) :=
  correction_writhe r s z hc (fun j => decide (j = c)) k

theorem prescribed_writhe {mark : C → V} (h : Function.RightInverse mark color)
    (w : C → ℤ) (c : C) :
    colorWrithe c (correctedLink r s z hc (marked color mark w)) =
      colorWrithe c (framedDiagram r s z hc) + w c := by
  rw [color_writhe_change,prescribed_winding r s z hc h]

theorem prescribed_injective {mark : C → V} (h : Function.RightInverse mark color) :
    Function.Injective (fun w : C → ℤ => correctedLink r s z hc (marked color mark w)) := by
  intro w w' e
  funext c
  have eq := congrArg (colorWrithe c) e
  change colorWrithe c (correctedLink r s z hc (marked color mark w)) =
    colorWrithe c (correctedLink r s z hc (marked color mark w')) at eq
  rw [prescribed_writhe r s z hc h,prescribed_writhe r s z hc h] at eq
  exact add_left_cancel eq

theorem prescribe_absolute {mark : C → V} (h : Function.RightInverse mark color)
    (target : C → ℤ) :
    ∃! w : C → ℤ,
      LeanK6.Divisibility.Framing.forget (correctedLink r s z hc (marked color mark w)) =
        LeanK6.Divisibility.Framing.forget (framedDiagram r s z hc) ∧
      ∀ c, colorWrithe c (correctedLink r s z hc (marked color mark w)) = target c := by
  let w := fun c => target c - colorWrithe c (framedDiagram r s z hc)
  refine ⟨w,⟨corrected_forget r s z hc _,?_⟩,?_⟩
  · intro c
    rw [prescribed_writhe r s z hc h]
    dsimp [w]
    ring
  · intro f hf
    funext c
    have e := hf.2 c
    rw [prescribed_writhe r s z hc h] at e
    dsimp [w]
    omega

end LeanK6.Divisibility.LinkPosition
end

