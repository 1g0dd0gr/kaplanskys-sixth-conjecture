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

public import LeanK6.LinkInvariants.HeightIntervals.Cuts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

def Interchanges (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (D R : V → ℤ)
    (s r : List V) : Prop :=
  ∃ es p, Picture σ y color 0 es s r p ∧ ∀ e ∈ es, Exchange R e.move ∧ Respects D e.move

theorem switch_list (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (q : BySwaps (Switch D R) s r) : Interchanges σ y color D R s r := by
  induction q with
  | refl s => exact ⟨[],_,.wires s,by simp⟩
  | @single l r i j h =>
    obtain ⟨o,he,hf⟩ := h
    let e : Event V := ⟨0,l,r,.cross i j o⟩
    have hp : ∃ p, Primitive σ y color e.move p := by
      dsimp only [e]
      cases o
      · exact ⟨_,.under _ _⟩
      · exact ⟨_,.over _ _⟩
    obtain ⟨p,hp⟩ := hp
    have hs : e.src = l ++ i :: j :: r := List.append_assoc l [i,j] r
    have ht : e.tgt = l ++ j :: i :: r := List.append_assoc l [j,i] r
    rw [← hs, ← ht]
    exact ⟨[e],_,.step e hp (.wires e.tgt),by simpa only [List.forall_mem_singleton] using And.intro he hf⟩
  | trans _ _ ih ik =>
    obtain ⟨es,p,hp,hu⟩ := ih
    obtain ⟨fs,q,hq,hv⟩ := ik
    obtain ⟨w,hw,_⟩ := hp.append hq
    exact ⟨_,_,hw,fun e he => (List.mem_append.mp he).elim (hu e) (hv e)⟩

theorem switch_exists (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (q : BySwaps (Switch D R) s r) : ∃ p, Swaps σ y color R s r p := by
  obtain ⟨es,p,hp,h⟩ := switch_list σ y color q
  exact ⟨_,Swaps.of_picture hp (fun e he => (h e he).1)⟩

theorem switches_layered {p} (h : Swaps σ y color R s r p)
    (q : BySwaps (Switch D R) s r) :
    ∃ B : Diagram (port σ y color D s) (port σ y color D r),
      Matches B.full (translate p) ∧ ∀ d, ∃ p',
      Swaps σ y color R (Layering.restrict D (only d) s) (Layering.restrict D (only d) r) p' ∧
        Matches (B.atDepth d) (translate p') := by
  obtain ⟨es,p',hp,h'⟩ := switch_list σ y color q
  have x := Swaps.of_picture hp (depth:=R) (fun e he => (h' e he).1)
  obtain ⟨B,hB,hh⟩ := hp.layered (depth:=D) (fun e he => (h' e he).2)
  refine ⟨_,hB.trans (.of_eq (translate_eq (x.unique h))),?_⟩
  intro d
  obtain ⟨w,hw,hm⟩ := hh (only d)
  refine ⟨_,Swaps.of_picture hw ?_,hm⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact (h' _ (List.mem_filter.mp hf).1).1

variable [Finite V] {X' Y' Z' : V → ℝ} {t' : ℝ}

theorem section_swaps (p : SectionAt σ x y z c X Y Z t s) (q : SectionAt σ x y z c X' Y' Z' t' r)
    (sep : Separated σ x y z) (color : V → C) : ∃ f, Swaps σ y color (elevation σ y z c) s r f :=
  switch_exists σ y color (switches p q sep (Controls.self σ x y z c))

end LeanK6.Divisibility.Slabs
end

