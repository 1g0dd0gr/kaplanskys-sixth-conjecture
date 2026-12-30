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

public import LeanK6.LinkInvariants.PrismDecomposition.Event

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

def joint (ξ η ζ : V → ℝ) (i : V) := lift (η i) (ξ i,ζ i)

def pinAt (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (i : V) (h : ℝ) :=
  lift h (edgeAt σ ξ η i h,edgeAt σ ζ η i h)

theorem mix_coord (ξ η ζ : V → ℝ) (σ : Equiv.Perm V) (i : V) (x : ℝ) :
    blend (joint ξ η ζ i) (joint ξ η ζ (σ i)) x =
      lift (coord σ η i x) (coord σ ξ i x,coord σ ζ i x) :=
  blend_lift _ _ _ _ _

theorem pin_fraction (ξ ζ : V → ℝ) (w : η i ≠ η (σ i)) (h : ℝ) :
    pinAt σ ξ η ζ i h =
      blend (joint ξ η ζ i) (joint ξ η ζ (σ i)) (fraction σ η i h) := by
  rw [mix_coord,coord_height w,coord_fraction,coord_fraction]
  rfl

def included (b : Bool) (h k y : ℝ) : Prop :=
  if b then y ∈ Ico h k else y ∈ Ioc h k

def piece (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C) (h k : ℝ) :
    Pattern C := fun c p v =>
  ∃ i, line (col i) (joint ξ η ζ i) (joint ξ η ζ (σ i)) c p v ∧
    included (up σ η i) h k (p 1)

theorem piece_split (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C)
    (a : m ∈ Ioo h k) :
    piece σ ξ η ζ col h k = piece σ ξ η ζ col h m ⊔ piece σ ξ η ζ col m k := by
  have part (b : Bool) (y : ℝ) : included b h k y ↔ included b h m y ∨ included b m k y := by
    cases b <;> simp only [included,Bool.false_eq_true,ite_false,ite_true,mem_Ico,mem_Ioc] <;>
      constructor
    · rintro ⟨p,q⟩
      rcases le_or_gt y m with r|r
      · exact .inl ⟨p,r⟩
      exact .inr ⟨r,q⟩
    · rintro (⟨p,q⟩|⟨p,q⟩)
      · exact ⟨p,q.trans a.2.le⟩
      exact ⟨a.1.trans p,q⟩
    · rintro ⟨p,q⟩
      rcases lt_or_ge y m with r|r
      · exact .inl ⟨p,r⟩
      exact .inr ⟨r,q⟩
    rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨p,q.trans a.2⟩
    exact ⟨a.1.le.trans p,q⟩
  funext c p v
  change _ = (_ ∨ _)
  simp only [piece,part,and_or_left,exists_or]

theorem height_rises (n : η i < η (σ i)) : StrictMono (coord σ η i) := by
  intro a b u
  unfold coord
  nlinarith [mul_pos (sub_pos.mpr n) (sub_pos.mpr u)]

theorem height_falls (n : η (σ i) < η i) : StrictAnti (coord σ η i) := by
  intro a b u
  unfold coord
  nlinarith [mul_pos (sub_pos.mpr n) (sub_pos.mpr u)]

theorem clip_line {p q z v : E3} {d c : C} {a b : ℝ} {s : Bool}
    (x : 0 ≤ a) (y : b ≤ 1) (t : a < b)
    (r : ∀ u : ℝ, u ∈ Ico a b ↔ included s h k (blend p q u 1)) :
    line d (blend p q a) (blend p q b) c z v ↔
      line d p q c z v ∧ included s h k (z 1) := by
  rw [portion_is _ _ t,line]
  constructor
  · rintro ⟨e,⟨u,w,rfl⟩,m⟩
    exact ⟨⟨e,⟨u,⟨x.trans w.1,w.2.trans_le y⟩,rfl⟩,m⟩,(r u).mp w⟩
  rintro ⟨⟨e,⟨u,_,rfl⟩,m⟩,w⟩
  exact ⟨e,⟨u,(r u).mpr w,rfl⟩,m⟩

end LeanK6.Divisibility.Prism
end

