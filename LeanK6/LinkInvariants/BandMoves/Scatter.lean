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

public import LeanK6.LinkInvariants.BandMoves.Mix

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

variable {l r f g : Lineup C} {P Q : Pattern C} {i j : End C} {u v : Loc} {b₀ : Bool}

variable {n : ℕ} {D₀ : Fin n → End C} {X Y : Fin n → Loc}

def Scatter (l r : Lineup C) := ∀ t ∈ Ioo (0:ℝ) 1,
  (mix t l r).Pairwise (fun p q => p.2 ≠ q.2)

structure Safe (L R : ℝ) (l r : Lineup C) : Prop where
  tags_eq : tags l = tags r
  low : Within L R l
  high : Within L R r
  bottom : Ready l
  top : Ready r
  openPart : Scatter l r

theorem row_ne (h : (rowOf D₀ X).Pairwise (fun p q => p.2 ≠ q.2)) :
    Function.Injective X := by
  intro i j e
  rcases lt_trichotomy i j with m|m|m
  · exact (List.pairwise_ofFn.mp h m e).elim
  · exact m
  exact (List.pairwise_ofFn.mp h m e.symm).elim

theorem Scatter.inj (a : Scatter (rowOf D₀ X) (rowOf D₀ Y)) (h : s ∈ Ioo (0:ℝ) 1) :
    Function.Injective (fun i => blend (X i) (Y i) s) :=
  row_ne (by simpa only [mix_row] using a s h)

theorem Ready.inj (a : Ready (rowOf D₀ X)) {i j} (k : (D₀ i).2 = (D₀ j).2)
    (h : X i = X j) : i = j := by
  rcases lt_trichotomy i j with m|m|m
  · exact (List.pairwise_ofFn.mp a.separates m h k).elim
  · exact m
  exact (List.pairwise_ofFn.mp a.separates m h.symm k.symm).elim

theorem rising_between (e : tags l = tags r) (a : Rising l ∧ Gentle r ∨ Gentle l ∧ Rising r)
    (b : s ∈ Ioo (0:ℝ) 1) : Rising (mix s l r) := by
  obtain ⟨n,d,x,y,rfl,rfl⟩ := rows_of_tags e
  rw [mix_row]
  apply List.pairwise_ofFn.mpr
  intro i j h
  rcases a with ⟨a,c⟩|⟨a,c⟩
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (List.pairwise_ofFn.mp a h) (sub_pos.mpr b.2))
      (mul_le_mul_of_nonneg_left (List.pairwise_ofFn.mp c h) b.1.le)
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (List.pairwise_ofFn.mp a h) (sub_nonneg.mpr b.2.le))
    (mul_lt_mul_of_pos_left (List.pairwise_ofFn.mp c h) b.1)

theorem scatter_between (e : tags l = tags r) (a : Rising l ∧ Gentle r ∨ Gentle l ∧ Rising r) :
    Scatter l r :=
  fun _ b => (rising_between e a b).imp fun h t => h.ne (congrArg Prod.fst t)

theorem Placed.safe (p : Placed L R a l) (q : Placed L R a r) : Safe L R l r := by
  have e := p.colors.trans q.colors.symm
  exact ⟨e,p.inside,q.inside,p.order.ready,q.order.ready,
    scatter_between e (.inl ⟨p.order,q.order.gentle⟩)⟩

def oriented (i : End C) (p q : E3) : Pattern C :=
  if i.2 then line i.1 p q else line i.1 q p

def wires (h k : ℝ) (l r : Lineup C) : Pattern C := fun c p v =>
  ∃ t ∈ l.zip r, oriented t.1.1 (lift h t.1.2) (lift k t.2.2) c p v

@[simp] theorem wires_nil (h k : ℝ) : wires (C:=C) h k [] [] = ⊥ := by
  funext c p v
  change (∃ _ ∈ [], _) = False
  simp

theorem wires_cons (h k : ℝ) (p q : Post C) (l r : Lineup C) :
    wires h k (p::l) (q::r) =
      oriented p.1 (lift h p.2) (lift k q.2) ⊔ wires h k l r := by
  funext c u v
  simp [wires]

theorem wires_append (h k : ℝ) (a : tags l = tags r) (f g : Lineup C) :
    wires h k (l ++ f) (r ++ g) = wires h k l r ⊔ wires h k f g := by
  funext c u v
  simp only [wires,List.zip_append (length_eq a),List.mem_append,or_and_right,exists_or]
  rfl

end LeanK6.Divisibility.Bands
end

