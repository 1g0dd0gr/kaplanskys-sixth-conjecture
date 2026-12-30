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
public import LeanK6.LinkInvariants.HeightOrdering.Comparison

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

variable {u v : List V}

theorem runs_target (h : Runs s es t) (k : Runs s es u) : t = u := by
  induction es generalizing s with
  | nil => exact (show s = t from h).symm.trans k
  | cons e es ih => exact ih h.2 k.2

theorem runs_cut (h : Runs s (es ++ fs) t) : ∃ u, Runs s es u ∧ Runs u fs t := by
  induction es generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons e es ih =>
    obtain ⟨hs,ht⟩ := h
    obtain ⟨u,p,q⟩ := ih ht
    exact ⟨u,⟨hs,p⟩,q⟩

theorem runs_picture (k : V → ℤ) (r : Runs s es t)
    (sound : ∀ e ∈ es, LinkPosition.Valid σ x y z e)
    (hc : ∀ i, color (σ i) = color i) :
    ∃ p, Picture σ y color k es s t p := by
  obtain ⟨p,hp⟩ := r.realizes sound hc
  obtain ⟨q,hq⟩ := hp.twist k
  exact ⟨q,.twisted hq⟩

theorem Picture.append {p q} (h : Picture σ y color k es s u p)
    (l : Picture σ y color k fs u t q) :
    ∃ f, Picture σ y color k (es ++ fs) s t f ∧ Isotopic f (.stack p q) := by
  induction h with
  | wires => exact ⟨_,l,.symm (.wires_stack _)⟩
  | step e act _ ih =>
    obtain ⟨g,hg,hg'⟩ := ih l
    exact ⟨_,.step e act hg,.trans (.stack (.refl _) hg') (.symm (.stack_assoc ..))⟩

theorem Picture.split_at {p} (h : Picture σ y color k (es ++ fs) s t p) (r : Runs s es u) :
    ∃ a b, Picture σ y color k es s u a ∧ Picture σ y color k fs u t b ∧
      Isotopic p (.stack a b) := by
  induction es generalizing s with
  | nil =>
    change s = u at r
    subst u
    exact ⟨_,_,.wires _,h,.symm (.wires_stack _)⟩
  | cons e es ih =>
    cases h with
    | step _ act tail =>
      obtain ⟨a,b,ha,hb,h'⟩ := ih tail r.2
      exact ⟨_,b,.step e act ha,hb,.trans (.stack (.refl _) h') (.symm (.stack_assoc ..))⟩

theorem Picture.split {p} (h : Picture σ y color k (es ++ fs) s t p) :
    ∃ u a b, Picture σ y color k es s u a ∧ Picture σ y color k fs u t b ∧
      Isotopic p (.stack a b) := by
  obtain ⟨u,r,_⟩ := runs_cut h.runs
  exact ⟨u,h.split_at r⟩

theorem Picture.glue {p a b} (h : Picture σ y color k (es ++ fs) s t p)
    (ha : Picture σ y color k es s u a) (hb : Picture σ y color k fs u t b) :
    Isotopic p (.stack a b) := by
  obtain ⟨q,hq,hi⟩ := ha.append hb
  cases h.determined hq
  exact hi

theorem paste {A B D A' B' D' : Ends C}
    {p : Tangle C A B} {q : Tangle C B D}
    {p' : Tangle C A' B'} {q' : Tangle C B' D'}
    {a : Tangle C A A'} {b : Tangle C B B'} {d : Tangle C D D'}
    (hp : Isotopic (.stack p b) (.stack a p'))
    (hq : Isotopic (.stack q d) (.stack b q')) :
    Isotopic (.stack (.stack p q) d) (.stack a (.stack p' q')) :=
  .trans (.stack_assoc ..) (.trans (.stack (.refl _) hq)
    (.trans (.symm (.stack_assoc ..)) (.trans (.stack hp (.refl _)) (.stack_assoc ..))))

theorem paste_iso {A B D A' B' D' : Ends C}
    {p : Tangle C A B} {q : Tangle C B D} {f : Tangle C A D}
    {p' : Tangle C A' B'} {q' : Tangle C B' D'} {f' : Tangle C A' D'}
    {a : Tangle C A A'} {b : Tangle C B B'} {d : Tangle C D D'}
    (hf : Isotopic f (.stack p q)) (hf' : Isotopic f' (.stack p' q'))
    (hp : Isotopic (.stack p b) (.stack a p'))
    (hq : Isotopic (.stack q d) (.stack b q')) :
    Isotopic (.stack f d) (.stack a f') :=
  .trans (.stack hf (.refl _)) (.trans (paste hp hq) (.stack (.refl _) (.symm hf')))

end LeanK6.Divisibility.Layering
end

