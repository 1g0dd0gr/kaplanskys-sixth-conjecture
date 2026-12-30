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

public import LeanK6.LinkInvariants.PrismDecomposition.Read
public import LeanK6.LinkInvariants.HeightIntervals.Closed
public import LeanK6.LinkInvariants.ColoredTangles.Components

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

theorem piece_full (σ : Equiv.Perm V) (ξ ζ : V → ℝ) (col : V → C)
    (a : ∀ i, η i ∈ Ioo h k) :
    piece σ ξ η ζ col h k = drawing (joint ξ η ζ) (joint ξ η ζ ∘ σ) col := by
  funext c p q
  apply propext
  constructor
  · rintro ⟨i,w,_⟩
    exact ⟨i,w⟩
  rintro ⟨i,w⟩
  refine ⟨i,w,?_⟩
  obtain ⟨t,b,rfl⟩ := w.2.1
  have y : blend (joint ξ η ζ i) ((joint ξ η ζ ∘ σ) i) t 1 ∈ Ioo h k :=
    blend_in (a i) (a (σ i)) ⟨b.1,b.2.le⟩
  unfold included
  split
  · exact ⟨y.1.le,y.2⟩
  exact ⟨y.1,y.2.le⟩

theorem trace_whole [Finite V] {p : Tangle C .empty .empty}
    (r : Regular ξ η) (n : NoShort σ)
    (v : Realizes σ ξ η ζ col es [] [] p)
    (d : ∀ e ∈ es, StrictDepth σ η ζ e)
    (a : Trace σ ξ η ζ es) :
    ∃ F : Raw C 1 1, movie F = Movies.read p ∧
      Whole F (drawing (joint ξ η ζ) (joint ξ η ζ ∘ σ) col) := by
  obtain ⟨L,R,b,y,z⟩ := Slabs.enclose ξ
  obtain ⟨h,k,t,j,f⟩ := Slabs.enclose η
  have g : Span σ ξ η h k es :=
    ⟨t,a.increasing,fun e he => Slabs.bounded_critical j f (a.sound e he).critical,
      fun x _ hx => (a.complete x).mp hx⟩
  have u : Slice σ ξ η h [] :=
    slice_of_no_below fun _ w c => w.not_gt (Slabs.bounded_critical j f c).1
  obtain ⟨F,x,w⟩ := realizes_stage r n (fun i => ⟨y i,z i⟩) v d g u
  rw [piece_full _ _ _ _ (fun i => ⟨j i,f i⟩)] at w
  exact ⟨F,x,_,_,_,_,b,w⟩

open Spatial

theorem joint_eq {n : ℕ} (v : C → Fin n → E3) :
    joint (xCoord v) (yCoord v) (zCoord v) = Function.uncurry v := by
  funext i
  exact lift_spot _

theorem polygon_whole [Finite C] {n : ℕ} [NeZero n] {v : C → Fin n → E3}
    (p : Polygon v) (a : C → D) :
    ∃ F : Raw D 1 1, movie F = Movies.read (p.plainDiagram a) ∧ Whole F (net v a) := by
  have e := trace_whole p.regular p.short (p.swept.plain a) p.swept.depth p.swept.trace
  rw [joint_eq] at e
  exact e

theorem sound : Strands.Sound := by
  intro C B D _ _ n m _ _ v w p q a b t
  obtain ⟨F,i,x⟩ := polygon_whole p a
  obtain ⟨G,j,y⟩ := polygon_whole q b
  exact x.deform y (agreement i j (Framing.same_iff.mp t))

end LeanK6.Divisibility.Prism
end

