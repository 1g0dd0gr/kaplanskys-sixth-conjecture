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

public import LeanK6.LinkInvariants.RibbonTangles.Slots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Diagrams, cable joins and meridian expansion (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


variable {I : Type*} {K : Type*} {E E' : Type}
    {d : I → ℕ} {c : E → I} {c' : E' → I}

/-- A predicate on the matrix entries of the diagrams with specified free
ports. The ports are lists and repetitions of a color are retained. -/
abbrev Diag (K : Type*) (d : I → ℕ) :=
  (s t : List I) → Array K d s t → Prop

/-- A tensor at a vertex with incoming ports `u` and outgoing ports `v`.
Global assignments are read only at these occurrences. The ordering of
both words matters. -/
def Shows (D : Diag K d) (c : E → I) (u v : List E) (A : Chart K d c) : Prop :=
  ∃ (s t : List I) (F : Array K d s t), D s t F ∧ s = u.map c ∧ t = v.map c ∧
    ∀ (x y : Choice d c) (i : WordIndex d s) (j : WordIndex d t),
      digits i = u.map (fun e => (x e).val) →
      digits j = v.map (fun e => (y e).val) → A x y = F j i

namespace Shows
variable {D : Diag K d} {u v : List E} {A B : Chart K d c}

theorem read (h : Shows D c u v A) :
    ∃ F, D (u.map c) (v.map c) F ∧
      ∀ x y, A x y = F (pick d c v y) (pick d c u x) := by
  obtain ⟨_,_,F,hF,rfl,rfl,ha⟩ := h
  exact ⟨F,hF,fun x y => ha x y _ _ (digits_pick u x) (digits_pick v y)⟩

theorem of_read (F : Array K d (u.map c) (v.map c)) (hF : D _ _ F)
    (ha : ∀ x y, A x y = F (pick d c v y) (pick d c u x)) :
    Shows D c u v A := by
  refine ⟨_,_,F,hF,rfl,rfl,fun x y i j hi hj => ?_⟩
  rw [← digits_pick u x] at hi
  rw [← digits_pick v y] at hj
  rw [digits_injective hi,digits_injective hj,ha]

theorem uses (h : Shows D c u v A) {x x' y y' : Choice d c}
    (hx : ∀ e ∈ u, x e = x' e) (hy : ∀ e ∈ v, y e = y' e) :
    A x y = A x' y' := by
  obtain ⟨F,_,hf⟩ := h.read
  rw [hf,hf,pick_congr hx,pick_congr hy]

theorem congr (h : Shows D c u v A) (he : ∀ x y, A x y = B x y) :
    Shows D c u v B := (show A = B from funext fun x => funext (he x)) ▸ h

/-- The two port maps may differ. This is used for the cyclic copies, where
only the destination of the marked edge changes. -/
theorem relabel (h : Shows D c u v A) (f g : E → E')
    (s t : Choice d c' → Choice d c)
    (hf : ∀ e, c' (f e) = c e) (hg : ∀ e, c' (g e) = c e)
    (hs : ∀ (x : Choice d c') e, (s x e).val = (x (f e)).val)
    (ht : ∀ (x : Choice d c') e, (t x e).val = (x (g e)).val) :
    Shows D c' (u.map f) (v.map g) (fun x y => A (s x) (t y)) := by
  obtain ⟨U,V,F,hF,hu,hv,ha⟩ := h
  refine ⟨U,V,F,hF,?_,?_,fun x y i j hi hj => ha _ _ _ _ ?_ ?_⟩
  · simpa only [List.map_map,Function.comp_def,hf] using hu
  · simpa only [List.map_map,Function.comp_def,hg] using hv
  · simpa only [List.map_map,Function.comp_def,hs] using hi
  · simpa only [List.map_map,Function.comp_def,ht] using hj

/-- Restrict to a component without supplying any values on edges outside
that component. -/
theorem restrict {u v : List E'} (f : E' → E)
    (h : Shows D c (u.map f) (v.map f) A) :
    ∃ B : Chart K d (c ∘ f), Shows D (c ∘ f) u v B ∧
      ∀ x y, A x y = B (fun e => x (f e)) (fun e => y (f e)) := by
  obtain ⟨s,t,F,hF,hs,ht,ha⟩ := h
  rw [List.map_map] at hs ht
  subst s t
  refine ⟨fun x y => F (pick d (c ∘ f) v y) (pick d (c ∘ f) u x),
    of_read F hF (fun _ _ => rfl),fun x y => ha x y _ _ ?_ ?_⟩ <;>
    simp only [digits_pick,List.map_map,Function.comp_def]

end Shows

variable [Field K]

/-- The diagram after joining an output from a first diagram with an input
of a distinct second diagram. -/
def splice [DecidableEq E] (e : E) (A B : Chart K d c) : Chart K d c :=
  fun x y => ∑ i : Index d c e,
    A x (Function.update y e i) * B (Function.update x e i) y

/-- The three local operations used in a connected component. Reordering
moves whole cables by braids, a tree join retracts an invariant column
against a row, and closure places the unit-isotypic projector on *each*
remaining cable. The last identity has no graph parameter. -/
structure Calculus (D : Diag K d) (N : ℕ) (Allowed : K → Prop) : Prop where
  reorder : ∀ {E : Type} {c : E → I} {u v w z : List E} {A : Chart K d c},
    Shows D c u v A → u.Perm w → v.Perm z → Shows D c w z A
  join : ∀ {E : Type} [DecidableEq E] {c : E → I} {e : E} {u v w z : List E}
      {A B : Chart K d c}, Shows D c u (e :: v) A → Shows D c (e :: w) z B →
      e ∉ v → e ∉ w → Shows D c (u ++ w) (v ++ z) (splice e A B)
  close : ∀ {s : List I} {F : Array K d s s}, D s s F →
    ∃ (n : ℕ) (z : Fin n → ℤ) (J : Fin n → K), (∀ i, Allowed (J i)) ∧
      (N : K) ^ (2 * s.length) * ∑ j, F j j = ∑ i, (z i : K) * J i

variable {D : Diag K d} {N : ℕ} {Allowed : K → Prop}

theorem Calculus.seal (κ : Calculus D N Allowed) [DecidableEq E]
    {l : List E} {A : Chart K d c} (h : Shows D c l l A) (hl : l.Nodup) (x : Choice d c) :
    ∃ (n : ℕ) (z : Fin n → ℤ) (J : Fin n → K), (∀ i, Allowed (J i)) ∧
      (N : K)^(2 * l.length) * sumWires d c l x (fun y => A y y) =
        ∑ i, (z i : K) * J i := by
  obtain ⟨F,hF,ha⟩ := h.read
  obtain ⟨n,z,J,hJ,hc⟩ := κ.close hF
  refine ⟨n,z,J,hJ,?_⟩
  simp only [ha]
  rw [sumWires_pick l hl x (fun j => F j j)]
  simpa only [List.length_map] using hc

end LeanK6.Ribbon
