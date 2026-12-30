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
public import LeanK6.LinkInvariants.HeightOrdering.Swaps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event Primitive Runs Twisted Realizes row block label surround adjusted)

variable {V : Type*} {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k depth : V → ℤ}
  {es fs : List (Event V)} {s t : List V} {log : List (V × Bool)}

variable {u v : List V} {k' : V → ℤ}

theorem Picture.shuffle {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k' fs u v q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hi : ∀ d p' q', Picture σ y color k (restrictEvents depth (only d) es)
        (restrict depth (only d) s) (restrict depth (only d) t) p' →
      Picture σ y color k' (restrictEvents depth (only d) fs)
        (restrict depth (only d) u) (restrict depth (only d) v) q' →
      Matches (translate p') (translate q')) :
    Isotopic (.stack p b) (.stack a q) := by
  obtain ⟨D,hD,H⟩ := h.layered hd
  obtain ⟨E,hE,K⟩ := h'.layered hd'
  obtain ⟨A,hA,hc⟩ := ha.layered
  obtain ⟨B,hB,hc'⟩ := hb.layered
  apply iso_of_translate
  rw [Braiding.stack, Braiding.stack]
  apply ((hD.stack hB).cast (hA.stack hE)).mp
  apply hc.commute hc'
  intro d
  obtain ⟨p',hp',e⟩ := H (only d)
  obtain ⟨q',hq',f⟩ := K (only d)
  exact e.trans ((hi d _ _ hp' hq').trans f.symm)

theorem Picture.match_of_same {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q) (he : es = fs) (hs : s = u) (ht : t = v) :
    Matches (translate p) (translate q) := by
  subst fs u v
  rw [h.determined h']

theorem Picture.shuffle_same {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hi : ∀ d, restrictEvents depth (only d) es = restrictEvents depth (only d) fs) :
    Isotopic (.stack p b) (.stack a q) :=
  h.shuffle h' hd hd' ha hb fun d _ _ hp hq =>
    hp.match_of_same hq (hi d) (ha.aligned d) (hb.aligned d)

def script (es : List (Event V)) : List (Event V) :=
  es.map fun e => { e with height := 0 }

theorem Picture.script {p} (h : Picture σ y color k es s t p) :
    Picture σ y color k (Layering.script es) s t p := by
  induction h with
  | wires => exact .wires _
  | step e hp _ ih => exact .step { e with height := 0 } hp ih

theorem Picture.shuffle_script {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hi : ∀ d, Layering.script (restrictEvents depth (only d) es) =
      Layering.script (restrictEvents depth (only d) fs)) :
    Isotopic (.stack p b) (.stack a q) :=
  h.shuffle h' hd hd' ha hb fun d _ _ hp hq =>
    hp.script.match_of_same hq.script (hi d) (ha.aligned d) (hb.aligned d)

theorem Picture.compare_script {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs s t q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (hi : ∀ d, Layering.script (restrictEvents depth (only d) es) =
      Layering.script (restrictEvents depth (only d) fs)) :
    Isotopic p q :=
  .trans (.symm (.stack_wires _))
    (.trans (h.shuffle_script h' hd hd' (.wires _) (.wires _) hi) (.wires_stack _))

end LeanK6.Divisibility.Layering
end

