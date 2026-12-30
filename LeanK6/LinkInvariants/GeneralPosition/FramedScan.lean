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
public import LeanK6.LinkInvariants.GeneralPosition.Twisted

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links LeanK6.Divisibility.Framing

variable {I : Type*} {C : Type} {σ : Equiv.Perm V} {x y z : V → ℝ}
  {color : V → C} {π : V → I} {mark : I → V} {es : List (Event V)}

theorem marked_zero (π : V → I) (mark : I → V) : marked π mark 0 = 0 := by
  funext i
  simp [marked]

theorem Twisted.marked_signs {s t : List V} {w : I → ℤ} {p log}
    (A : Twisted σ x y z color (marked π mark w) es s t p log)
    (T : Trace σ x y z es) (r : Regular x y) (n : NoShort σ)
    (sectioned : Function.RightInverse mark π) (c : I) :
    onComponent π c log = curlSigns (w c) := by
  rw [A.record,T.marked_signs r n sectioned]

theorem DrawsTwists.marked_signs {w : I → ℤ} {D log}
    (A : DrawsTwists σ x y z color (marked π mark w) D log)
    (r : Regular x y) (s : NoShort σ) (sectioned : Function.RightInverse mark π) (c : I) :
    onComponent π c log = curlSigns (w c) := by
  obtain ⟨_,T,H⟩ := A
  exact H.marked_signs T r s sectioned c

variable [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
  (hc : ∀ i, color (σ i) = color i)

def correctedDiagram (k : V → ℤ) : Tangle C .empty .empty :=
  ((diagram_draws r s z hc).twist k).choose

def correctionRecord (k : V → ℤ) : List (V × Bool) :=
  ((diagram_draws r s z hc).twist k).choose_spec.choose

theorem corrected_draws (k : V → ℤ) :
    DrawsTwists σ x y z color k (correctedDiagram r s z hc k) (correctionRecord r s z hc k) :=
  ((diagram_draws r s z hc).twist k).choose_spec.choose_spec

theorem corrected_same (k : V → ℤ) :
    Same (correctedDiagram r s z hc k) (diagram r s z hc) :=
  (corrected_draws r s z hc k).same (diagram_draws r s z hc) r s

theorem corrected_zero : correctedDiagram r s z hc 0 = diagram r s z hc :=
  ((corrected_draws r s z hc 0).determined (diagram_draws r s z hc).twist_zero r s).1

theorem correctionRecord_zero : correctionRecord r s z hc 0 = [] :=
  ((corrected_draws r s z hc 0).determined (diagram_draws r s z hc).twist_zero r s).2

def correctedLink (k : V → ℤ) : FramedLink C :=
  Quot.mk Isotopic (correctedDiagram r s z hc k)

theorem correctedLink_zero : correctedLink r s z hc 0 = framedDiagram r s z hc :=
  congrArg (Quot.mk Isotopic) (corrected_zero r s z hc)

theorem corrected_forget (k : V → ℤ) :
    forget (correctedLink r s z hc k) = forget (framedDiagram r s z hc) :=
  same_iff.mpr (corrected_same r s z hc k)

theorem corrected_realizes (k : V → ℤ) (T : Trace σ x y z es) :
    Twisted σ x y z color k es [] [] (correctedDiagram r s z hc k) (correctionRecord r s z hc k) := by
  obtain ⟨fs,U,H⟩ := corrected_draws r s z hc k
  exact U.determined T r s ▸ H

theorem corrected_spatial (A : InteriorsDisjoint σ x y z) (k : V → ℤ) :
    ∃! es, Trace σ x y z es ∧ (∀ e ∈ es, StrictDepth σ y z e) ∧
      Twisted σ x y z color k es [] [] (correctedDiagram r s z hc k)
        (correctionRecord r s z hc k) := by
  obtain ⟨es,T,strict⟩ := scan_spatial r s A
  exact ⟨es,⟨T,strict,corrected_realizes r s z hc k T⟩,fun _ H => H.1.determined T r s⟩

theorem prescribed_signs (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    onComponent π c (correctionRecord r s z hc (marked π mark w)) = curlSigns (w c) :=
  (corrected_draws r s z hc _).marked_signs r s sectioned c

theorem prescribed_winding (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    winding (onComponent π c (correctionRecord r s z hc (marked π mark w))) = w c := by
  rw [prescribed_signs r s z hc sectioned,curlSigns_winding]

theorem prescribed_length (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    (onComponent π c (correctionRecord r s z hc (marked π mark w))).length = (w c).natAbs := by
  rw [prescribed_signs r s z hc sectioned,curlSigns_length]

theorem prescribed_zero (π : V → I) (mark : I → V) :
    correctedDiagram r s z hc (marked π mark 0) = diagram r s z hc := by
  rw [marked_zero,corrected_zero]

theorem prescribed_components (choose : Components σ → V)
    (sectioned : Function.RightInverse choose (component σ)) (w : Components σ → ℤ) :
    let k := marked (component σ) choose w
    Same (correctedDiagram r s z hc k) (diagram r s z hc) ∧
      ∀ c, winding (onComponent (component σ) c (correctionRecord r s z hc k)) = w c :=
  ⟨corrected_same r s z hc _,prescribed_winding r s z hc sectioned w⟩

end LeanK6.Divisibility.LinkPosition
end

