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

public import LeanK6.LinkInvariants.CrossingSequence.TipRead

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SweepRead
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function Annulus Annulus.Leg Radial Spatial LinkPosition
open scoped Classical
variable {m n : ℕ} [NeZero n] {g : Equiv.Perm (Fin m)} {b : SpatialBraid.Travel g} {i j : Fin m}
    {s t u r a d ε x y z : ℝ} {C : Type*} {D : Type}
    {es : List (SpatialBraid.Event m)} {e : SpatialBraid.Event m} {A B : Leg m}
    {P : Leg m → ℝ → E3} {v : C → Fin n → E3}
    {p q w : Vertex C n} {Y : SpatialBraid.Event m → ℝ}

open Tokens

def schedule (P : Leg m → ℝ → E3) (es : List (SpatialBraid.Event m)) (Y : SpatialBraid.Event m → ℝ)
    (κ : Fin m → D) : List (ℝ × Token D) :=
  (List.ofFn fun i => (low P i 1,position i,Mark.create (κ i) false)).reverse ++
    es.map (fun e => (Y e,crossing D e)) ++
    (List.ofFn fun i : Fin m => (high P i 1,position i,Mark.erase))

variable {κ : Fin m → D} {c : C → D} {X : ℝ × Token D} {R : Event (Vertex C n)}
    {ls : List (Event (Vertex C n))}

theorem schedule_mem :
    X ∈ schedule P es Y κ ↔
      ((∃ i, (low P i 1,position i,Mark.create (κ i) false) = X) ∨
        (∃ e ∈ es, (Y e,crossing D e) = X)) ∨
        (∃ i, (high P i 1,position i,Mark.erase) = X) := by
  simp only [schedule,List.mem_append,List.mem_reverse,List.mem_map,List.mem_ofFn]

theorem schedule_sorted (h : Profile P b es Y) (κ : Fin m → D) :
    (schedule P es Y κ).Pairwise (fun x y => x.1 < y.1) := by
  simp only [schedule,List.pairwise_append,List.pairwise_reverse,List.pairwise_ofFn,List.pairwise_map,
    List.mem_reverse,List.mem_map,List.mem_append,List.mem_ofFn]
  refine ⟨⟨h.nested.lower,h.ordered,?_⟩,h.nested.upper,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨e,he,rfl⟩
    exact ((h.marked _ he).full (fall i)).1
  · rintro _ (⟨i,rfl⟩|⟨e,he,rfl⟩) _ ⟨j,rfl⟩
    · exact (h.nested.below _).trans (h.nested.above _)
    · exact ((h.marked _ he).full (fall j)).2

def stamp (v : C → Fin n → E3) (c : C → D) (R : Event (Vertex C n)) :=
  (record (cycle C n) (yCoord v) (along n c) R).map (Prod.mk R.height)

theorem stamp_height (h : stamp v c R = some X) : R.height = X.1 := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem stamp_sorted (T : Trace (cycle C n) (xCoord v) (yCoord v) (zCoord v) ls) (c : C → D) :
    (ls.filterMap (stamp v c)).Pairwise (fun x y => x.1 < y.1) := by
  apply List.pairwise_filterMap.mpr
  apply T.increasing.imp
  intro _ _ e _ f _ g
  exact (stamp_height f).symm.trans_lt (e.trans_eq (stamp_height g))

theorem stamp_sound [Finite C] (u : Anchors P v c κ) (h : Profile P b es Y)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (s : stamp v c R = some X) : X ∈ schedule P es Y κ := by
  obtain ⟨x,l,rfl⟩ := Option.map_eq_some_iff.mp s
  apply schedule_mem.mpr
  cases hm : R.move with
  | birth w p q =>
    obtain ⟨i,t,k⟩ := read_birth u h a hm
    exact .inl (.inl ⟨i,Prod.ext t.symm (Option.some.inj (k.symm.trans l))⟩)
  | death w p q =>
    obtain ⟨i,t,k⟩ := read_death u h a hm
    exact .inr ⟨i,Prod.ext t.symm (Option.some.inj (k.symm.trans l))⟩
  | pass w p q => simp [record,hm,Tokens.mark] at l
  | cross p q o =>
    obtain ⟨e,he,t,k⟩ := read_cross u.fit h c a hm
    exact .inl (.inr ⟨e,he,Prod.ext t.symm (Option.some.inj (k.symm.trans l))⟩)

end LeanK6.Divisibility.SweepRead
end

