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
public import LeanK6.LinkInvariants.GeneralPosition.Curls

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links LeanK6.Divisibility.Framing

variable {C : Type}

inductive Twisted (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C) (k : V → ℤ) :
    List (Event V) → (s t : List V) →
      Tangle C (row (label σ y color) s) (row (label σ y color) t) → List (V × Bool) → Prop where
  | wires (s : List V) :
      Twisted σ x y z color k [] s s (.wires (row (label σ y color) s)) []
  | step (e : Event V) {es : List (Event V)} {t : List V} {p q log}
      (valid : Valid σ x y z e)
      (action : Primitive σ y color e.move p)
      (rest : Twisted σ x y z color k es e.tgt t q log) :
      Twisted σ x y z color k (e :: es) e.src t
        ((surround (label σ y color) e
          (adjusted (label σ y color) k e.move p)).stack q)
        ((decorate (label σ y color) k e.move).log ++ log)

def DrawsTwists (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C) (k : V → ℤ)
    (D : Tangle C .empty .empty) (log : List (V × Bool)) : Prop :=
  ∃ es, Trace σ x y z es ∧ Twisted σ x y z color k es [] [] D log

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k : V → ℤ}
  {s t : List V} {es : List (Event V)} {D D' : Tangle C .empty .empty}
  {log log' : List (V × Bool)}

theorem twistLog_cons (e : Event V) (es : List (Event V)) (k : V → ℤ) :
    twistLog (e :: es) k = e.move.introduced.flatMap (edgeLog k) ++ twistLog es k := by
  simp [twistLog,starts]

theorem Twisted.record {p} (a : Twisted σ x y z color k es s t p log) :
    log = twistLog es k := by
  induction a with
  | wires => rfl
  | step _ _ _ _ ih => rw [decorate_log,twistLog_cons,ih]

theorem Twisted.determined {p q} (a : Twisted σ x y z color k es s t p log)
    (b : Twisted σ x y z color k es s t q log') : p = q := by
  induction a generalizing log' with
  | wires => cases b; rfl
  | step e _ act _ ih =>
    cases b with
    | step _ _ act' rest' => rw [act.unique act',ih rest']

theorem Twisted.erase {p} (a : Twisted σ x y z color k es s t p log) :
    ∃ q, Realizes σ x y z color es s t q ∧ Same p q := by
  induction a with
  | wires s => exact ⟨_,.wires s,.framed (.refl _)⟩
  | step e valid act _ ih =>
    obtain ⟨q,plain,same⟩ := ih
    exact ⟨_,.step e valid act plain,
      .stack (surround_same _ e (adjusted_same σ y color k _ _)) same⟩

theorem Realizes.twist {p} (a : Realizes σ x y z color es s t p) (k : V → ℤ) :
    ∃ q, Twisted σ x y z color k es s t q (twistLog es k) := by
  induction a with
  | wires s => exact ⟨_,.wires s⟩
  | step e valid act _ ih =>
    obtain ⟨q,tail⟩ := ih
    have b := Twisted.step e valid act tail
    rw [decorate_log,← twistLog_cons] at b
    exact ⟨_,b⟩

theorem Realizes.twist_zero {p} (a : Realizes σ x y z color es s t p) :
    Twisted σ x y z color 0 es s t p [] := by
  induction a with
  | wires s => exact .wires s
  | step e valid act _ ih =>
    have b := Twisted.step e valid act ih
    have no (m : Move V) : (decorate (label σ y color) 0 m).log = [] := by
      cases m <;> simp [decorate,edgeLog]
    rw [adjusted_zero,no] at b
    exact b

theorem Trace.twisted (T : Trace σ x y z es) (hc : ∀ i, color (σ i) = color i)
    (k : V → ℤ) :
    ∃! D : Tangle C .empty .empty, Twisted σ x y z color k es [] [] D (twistLog es k) := by
  obtain ⟨_,a,_⟩ := T.realizes hc
  obtain ⟨D,b⟩ := a.twist k
  exact ⟨D,b,fun _ h => h.determined b⟩

theorem DrawsTwists.determined [Finite V] (a : DrawsTwists σ x y z color k D log)
    (b : DrawsTwists σ x y z color k D' log') (r : Regular x y) (s : NoShort σ) :
    D = D' ∧ log = log' := by
  obtain ⟨es,T,ha⟩ := a
  obtain ⟨fs,U,hb⟩ := b
  obtain rfl := T.determined U r s
  exact ⟨ha.determined hb,ha.record.trans hb.record.symm⟩

theorem DrawsTwists.erase (a : DrawsTwists σ x y z color k D log) :
    ∃ D', Draws σ x y z color D' ∧ Same D D' := by
  obtain ⟨es,T,h⟩ := a
  obtain ⟨D',plain,same⟩ := h.erase
  exact ⟨D',⟨es,T,plain⟩,same⟩

theorem DrawsTwists.same [Finite V] (a : DrawsTwists σ x y z color k D log)
    (b : Draws σ x y z color D') (r : Regular x y) (s : NoShort σ) : Same D D' := by
  obtain ⟨d,hd,same⟩ := a.erase
  exact hd.determined b r s ▸ same

theorem Draws.twist_zero (a : Draws σ x y z color D) : DrawsTwists σ x y z color 0 D [] := by
  obtain ⟨es,T,h⟩ := a
  exact ⟨es,T,h.twist_zero⟩

theorem Draws.twist (a : Draws σ x y z color D) (k : V → ℤ) :
    ∃ D' log, DrawsTwists σ x y z color k D' log := by
  obtain ⟨es,T,h⟩ := a
  obtain ⟨D',tw⟩ := h.twist k
  exact ⟨D',_,es,T,tw⟩

end LeanK6.Divisibility.LinkPosition
end

