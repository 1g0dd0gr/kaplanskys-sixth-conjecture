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

public import LeanK6.LinkInvariants.HeightIntervals.Pivot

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

variable {X' Y' Z' : V → ℝ} {t' u' : ℝ} {d : ℤ}

theorem no_end (hi : Active σ y i a) (hi' : Active σ y i b) (e : EndsAt σ v i) :
    (a < y v ∧ b < y v) ∨ (y v < a ∧ y v < b) := by
  rcases e with rfl|rfl <;> rcases hi with ⟨_,_⟩|⟨_,_⟩ <;>
    rcases hi' with ⟨_,_⟩|⟨_,_⟩ <;> grind

theorem depth_continues (e : edgeAt σ z y i h = edgeAt σ z y j h)
    (u : (a < h ∧ b < h) ∨ (h < a ∧ h < b)) (p : edgeAt σ z y i a < edgeAt σ z y j a) :
    edgeAt σ z y i b < edgeAt σ z y j b := by
  rw [edge_shift σ z y i h a,edge_shift σ z y j h a,e] at p
  rcases u with u|u
  · exact lt_before e (lt_of_not_ge fun w => (lt_of_add_lt_add_left p).not_ge
      (mul_le_mul_of_nonpos_right w (sub_nonpos.mpr u.1.le))) u.2
  exact lt_after e ((mul_lt_mul_iff_of_pos_right (sub_pos.mpr u.1)).mp
    (lt_of_add_lt_add_left p)) u.2

variable [Finite V]
local notation "H" => depth σ x y z h
local notation "kept" => Layering.restrict H (only d)

theorem through_levels (a₀ : SectionAt σ x y z a X Y Z t s)
    (a₁ : SectionAt σ x y z a X' Y' Z' t' s')
    (b₀ : SectionAt σ x y z b X Y Z u r) (sep : Separated σ x y z)
    (ctrl : Controls σ x y z h x y z a) (hs : kept s = kept r)
    (color : V → C) :
    ∃ p, Swaps σ y color (elevation σ y z a) (kept s) (kept s') p ∧
      Swaps σ y color (elevation σ y z b) (kept s) (kept s') p := by
  apply simultaneous_swaps _ _ _ ((a₀.perm a₁).filter _)
  intro i j e f
  have hi : i ∈ kept s := e.subset (by simp)
  have hj : j ∈ kept s := e.subset (by simp)
  have hi' := (a₀.mem i).mp (List.mem_filter.mp hi).1
  have hj' := (a₀.mem j).mp (List.mem_filter.mp hj).1
  have hr := (b₀.mem i).mp (List.mem_filter.mp (hs ▸ hi : i ∈ kept r)).1
  have hd : H i = H j := (of_decide_eq_true (List.mem_filter.mp hi).2 :
    H i = d).trans (of_decide_eq_true (List.mem_filter.mp hj).2).symm
  have ne : i ≠ j := by simpa using (a₀.slice.nodup.sublist (e.trans (List.filter_sublist ..)))
  obtain ⟨v,ev,w⟩ := depth_collision sep (ctrl.touches (active_closed hi'))
    (ctrl.touches (active_closed hj')) hd ne
  have g := no_end hi' hr w.first
  rw [ev] at g
  have ex := (depth_eq.mp hd).1
  have ez := (a₀.flip a₁ sep (e.trans (List.filter_sublist ..)) (f.trans (List.filter_sublist ..))).2
  rcases lt_or_gt_of_ne ez with m|m
  · have m' := depth_continues ex g m
    exact ⟨(elevation_lt m).ne,(elevation_lt m').ne,iff_of_false
      (elevation_lt m).not_gt (elevation_lt m').not_gt⟩
  have m' := depth_continues ex.symm g m
  exact ⟨(elevation_lt m).ne.symm,(elevation_lt m').ne.symm,iff_of_true (elevation_lt m) (elevation_lt m')⟩

theorem through_square (a₀ : SectionAt σ x y z a X Y Z t s)
    (a₁ : SectionAt σ x y z a X' Y' Z' t' s')
    (b₀ : SectionAt σ x y z b X Y Z u r) (sep : Separated σ x y z)
    (ctrl : Controls σ x y z h x y z a) {p q f g}
    (P : Picture σ y color K [] (kept s) (kept r) p)
    (Q : Picture σ y color L [] (kept s') (kept r') q)
    (U : Swaps σ y color (elevation σ y z a) (kept s) (kept s') f)
    (W : Swaps σ y color (elevation σ y z b) (kept r) (kept r') g) :
    Square A f g p q := by
  obtain ⟨w,h₁,h₂⟩ := through_levels a₀ a₁ b₀ sep ctrl (empty_words P).1 color
  suffices fact : ∀ {s r s' r' : List V} {p q f g w},
      Picture σ y color K [] s r p → Picture σ y color L [] s' r' q →
      Swaps σ y color (elevation σ y z a) s s' f →
      Swaps σ y color (elevation σ y z b) r r' g →
      Swaps σ y color (elevation σ y z a) s s' w →
      Swaps σ y color (elevation σ y z b) s s' w → Square A f g p q from
    fact P Q U W h₁ h₂
  intro s r s' r' p q f g w P Q U W h₁ h₂
  cases P
  cases Q
  rw [Square,wires,wires,Category.id_comp,Category.comp_id,crossTo_unique U h₁,crossTo_unique W h₂]

end LeanK6.Divisibility.Slabs
end

