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

public import LeanK6.LinkInvariants.PrismDecomposition.Panels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Prism
open CategoryTheory LeanK6.Statements.Links
open Movies Bands Strands LinkApprox LinkPosition Set
open Braiding (Row cells flatten)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C D V : Type} {a b c d : Row C} {A B E F : Ends C}
    {L R h k m x z t u : ℝ} {l r f g : Lineup C} {P Q : Pattern C}

variable {σ : Equiv.Perm V} {ξ η ζ : V → ℝ} {col : V → C} {i j v : V}
    {e : Event V} {es : List (Event V)} {w : Move V} {s t : List V}

structure Span (σ : Equiv.Perm V) (ξ η : V → ℝ) (h k : ℝ) (es : List (Event V)) : Prop where
  proper : h < k
  ordered : es.Pairwise (fun u v => u.height < v.height)
  bounds : ∀ e ∈ es, e.height ∈ Ioo h k
  complete : ∀ x ∈ Icc h k, Critical σ ξ η x → ∃ e ∈ es, e.height = x

theorem Span.none (a : Span σ ξ η h k []) {x : ℝ} (t : x ∈ Icc h k) :
    ¬Critical σ ξ η x := by
  intro w
  obtain ⟨_,e,_⟩ := a.complete x t w
  exact List.not_mem_nil e

theorem Span.flat (a : Span σ ξ η h k []) (u : Slice σ ξ η h s) :
    Gap σ η h k s ∧ Slice σ ξ η k s := by
  have g : LinkPosition.Clear σ ξ η k h := by
    rintro x (⟨l,r⟩|⟨l,r⟩)
    · exact a.none ⟨l,r.le⟩
    exact ((a.proper.trans l).not_ge r).elim
  refine ⟨before_gap u a.proper g,fun i => ?_,?_⟩
  · rw [u.mem]
    apply g.stable
    have v := a.none (right_mem_Icc.mpr a.proper.le)
    exact fun e => e.elim (fun b => v (.inl ⟨i,b⟩)) (fun b => v (.inl ⟨σ i,b⟩))
  have t : LinkPosition.Clear σ ξ η h k := by
    rintro x (⟨l,r⟩|⟨l,r⟩)
    · exact ((r.trans a.proper).not_ge l).elim
    exact a.none ⟨l.le,r⟩
  refine List.Pairwise.imp_of_mem ?_ u.sorted
  intro i j x y z
  exact t.left (t.active ((u.mem _).mp x)) (t.active ((u.mem _).mp y)) z

theorem Span.breakpoint (a : Span σ ξ η h k (e::es)) :
    ∃ m, m ∈ Ioo e.height k ∧ ∀ u ∈ es, m < u.height := by
  cases es with
  | nil =>
    obtain ⟨m,l,r⟩ := exists_between (a.bounds e (.head _)).2
    exact ⟨m,⟨l,r⟩,fun _ v => (List.not_mem_nil v).elim⟩
  | cons u es =>
    obtain ⟨b,c⟩ := List.pairwise_cons.mp a.ordered
    obtain ⟨m,l,r⟩ := exists_between (b u (.head _))
    refine ⟨m,⟨l,r.trans (a.bounds u (.tail _ (.head _))).2⟩,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|z
    · exact r
    exact r.trans ((List.pairwise_cons.mp c).1 _ z)

theorem Span.split (a : Span σ ξ η h k (e::es)) :
    ∃ m, e.height ∈ Ioo h m ∧ LinkPosition.Clear σ ξ η e.height h ∧
      LinkPosition.Clear σ ξ η e.height m ∧ Span σ ξ η m k es := by
  obtain ⟨m,⟨l,r⟩,b⟩ := a.breakpoint
  have x := (a.bounds e (.head _)).1
  have z (u : ℝ) (t : u ∈ Icc h m) (n : u ≠ e.height) : ¬Critical σ ξ η u := by
    intro c
    obtain ⟨v,hv,rfl⟩ := a.complete _ ⟨t.1,t.2.trans r.le⟩ c
    rcases List.mem_cons.mp hv with rfl|v
    · exact n rfl
    exact (b _ v).not_ge t.2
  refine ⟨m,⟨x,l⟩,?_,?_,r,(List.pairwise_cons.mp a.ordered).2,
    fun w hw => ⟨b _ hw,(a.bounds _ (.tail _ hw)).2⟩,?_⟩
  · rintro u (⟨v,w⟩|⟨v,w⟩)
    · exact z _ ⟨v,(w.trans l).le⟩ w.ne
    exact ((x.trans v).not_ge w).elim
  · rintro u (⟨v,w⟩|⟨v,w⟩)
    · exact ((w.trans l).not_ge v).elim
    exact z _ ⟨(x.trans v).le,w⟩ v.ne'
  intro u t c
  obtain ⟨v,hv,rfl⟩ := a.complete _ ⟨(x.trans l).le.trans t.1,t.2⟩ c
  exact ⟨v,(List.mem_cons.mp hv).resolve_left fun e => (l.trans_le t.1).ne
    (congrArg Event.height e.symm),rfl⟩

end LeanK6.Divisibility.Prism
end

