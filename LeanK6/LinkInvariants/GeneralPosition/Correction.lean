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
public import LeanK6.LinkInvariants.GeneralPosition.Introduction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open scoped Classical

variable {I : Type*}

def curlSigns : ℤ → List Bool
  | .ofNat n => List.replicate n true
  | .negSucc n => List.replicate (n + 1) false

def winding (l : List Bool) : ℤ :=
  (l.map fun b => if b then (1 : ℤ) else -1).sum

theorem curlSigns_winding (k : ℤ) : winding (curlSigns k) = k := by
  cases k <;> simp [winding,curlSigns,List.sum_replicate] ; omega

theorem curlSigns_length (k : ℤ) : (curlSigns k).length = k.natAbs := by
  cases k <;> simp [curlSigns]

@[simp] theorem curlSigns_zero : curlSigns 0 = [] := rfl

def edgeLog (k : V → ℤ) (i : V) : List (V × Bool) :=
  (curlSigns (k i)).map (Prod.mk i)

def twistLog (es : List (Event V)) (k : V → ℤ) : List (V × Bool) :=
  (starts es).flatMap (edgeLog k)

def onComponent (π : V → I) (c : I) (log : List (V × Bool)) : List Bool :=
  (log.filter (fun p => decide (π p.1 = c))).map Prod.snd

def marked (π : V → I) (mark : I → V) (w : I → ℤ) (i : V) : ℤ :=
  if mark (π i) = i then w (π i) else 0

variable {π : V → I} {mark : I → V} {σ : Equiv.Perm V} {x y z : V → ℝ}
  {es : List (Event V)}

theorem marked_at (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    marked π mark w (mark c) = w c := by
  simp [marked,sectioned c]

theorem marked_off (w : I → ℤ) {i : V} (hi : mark (π i) ≠ i) :
    marked π mark w i = 0 := ite_eq_right hi

theorem onComponent_append (π : V → I) (c : I) (l q : List (V × Bool)) :
    onComponent π c (l ++ q) = onComponent π c l ++ onComponent π c q := by
  simp [onComponent]

theorem onComponent_edgeLog (sectioned : Function.RightInverse mark π)
    (w : I → ℤ) (c : I) (i : V) :
    onComponent π c (edgeLog (marked π mark w) i) =
      if i = mark c then curlSigns (w c) else [] := by
  by_cases eq : i = mark c
  · subst i
    have aux (l : List Bool) : onComponent π c (l.map (Prod.mk (mark c))) = l := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        change onComponent π c ([(mark c,a)] ++ l.map (Prod.mk (mark c))) = _
        rw [onComponent_append,ih]
        simp [onComponent,sectioned c]
    rw [ite_eq_left rfl,edgeLog,marked_at sectioned]
    exact aux _
  · rw [ite_eq_right eq]
    by_cases e : π i = c
    · have ne : mark (π i) ≠ i := by rw [e]; exact Ne.symm eq
      rw [edgeLog,marked_off w ne,curlSigns_zero]
      rfl
    · have aux (l : List Bool) : onComponent π c (l.map (Prod.mk i)) = [] := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          change onComponent π c ([(i,a)] ++ l.map (Prod.mk i)) = _
          rw [onComponent_append,ih]
          simp [onComponent,e]
      exact aux _

theorem marked_flatMap (sectioned : Function.RightInverse mark π)
    (w : I → ℤ) (c : I) (l : List V) (nd : l.Nodup) :
    onComponent π c (l.flatMap (edgeLog (marked π mark w))) =
      if mark c ∈ l then curlSigns (w c) else [] := by
  induction l with
  | nil => simp [onComponent]
  | cons i l ih =>
    rw [List.flatMap_cons,onComponent_append,onComponent_edgeLog sectioned,ih nd.of_cons]
    by_cases eq : i = mark c
    · subst i
      simp [nd.notMem]
    · simp [eq,Ne.symm eq]

theorem Trace.marked_signs (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    onComponent π c (twistLog es (marked π mark w)) = curlSigns (w c) := by
  rw [twistLog,marked_flatMap sectioned w c _ (T.starts_nodup r s),ite_eq_left (T.starts_mem r s _)]

theorem Trace.marked_winding (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    winding (onComponent π c (twistLog es (marked π mark w))) = w c := by
  rw [T.marked_signs r s sectioned,curlSigns_winding]

theorem Trace.marked_length (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (sectioned : Function.RightInverse mark π) (w : I → ℤ) (c : I) :
    (onComponent π c (twistLog es (marked π mark w))).length = (w c).natAbs := by
  rw [T.marked_signs r s sectioned,curlSigns_length]

theorem product_section (I : Type*) {n : ℕ} [NeZero n] :
    Function.RightInverse (fun c : I => (c, (0 : Fin n))) Prod.fst :=
  fun _ => rfl

end LeanK6.Divisibility.LinkPosition
end

