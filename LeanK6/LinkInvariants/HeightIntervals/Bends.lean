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

public import LeanK6.LinkInvariants.HeightIntervals.Acts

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

theorem snake_spin (c : C) (o : Bool) (p : strand c o ⟶ strand c o) :
    ((cup c o ≫ (p ⊚ 𝟙 (strand c (!o)))) ⊚ 𝟙 (strand c o)) ≫
      (𝟙 (strand c o) ⊚ cap c o) = p := by
  have h : (p ⊚ 𝟙 (strand c (!o)) ⊚ 𝟙 (strand c o)) ≫
      (𝟙 (strand c o) ⊚ cap c o) = (𝟙 (strand c o) ⊚ cap c o) ≫ p := by
    rw [both_id,both_comp,Category.comp_id,Category.id_comp]
    have g := both_comp (𝟙 (strand c o)) (cap c o) p (𝟙 (1 : Row C))
    rw [both_nil,Category.id_comp,Category.comp_id] at g
    exact g.symm
  have g := both_comp (cup c o) (𝟙 (strand c o)) (p ⊚ 𝟙 (strand c (!o))) (𝟙 (strand c o))
  rw [Category.id_comp] at g
  rw [← g,Category.assoc,both_assoc,h,← Category.assoc,snake]
  exact Category.id_comp p

structure CornerData (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (K : V → ℤ)
    (v i j : V) (c : C) (b m d : Bool) : Prop where
  ci : color i = c
  cv : color v = c
  cj : color j = c
  oi : up σ y i = b
  ov : up σ y v = m
  oj : up σ y j = d
  zv : K v = 0
  zj : K j = 0

namespace CornerData

variable {c : C}

theorem both_up (h : CornerData σ y color K v i j c true true true)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (forward v i j s r true true a b)
      (context (wiresAt σ y color s) (𝟙 (strand c true)) (wiresAt σ y color r)) := by
  apply two_actions (f:=𝟙 (strand c true)) (g:=𝟙 (strand c true))
  · exact Acts.event (acts_straight h.ci h.oi h.zv) rfl rfl
  · exact Acts.event (acts_straight h.cv h.ov h.zj) (by simp [farEvent,slot]) rfl
  exact Category.id_comp _

theorem bend_down (h : CornerData σ y color K v i j c true false true)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (backward v i j s r true true a b)
      (context (wiresAt σ y color s) (𝟙 (strand c true)) (wiresAt σ y color r)) := by
  apply two_actions (f:=𝟙 (strand c true) ⊚ cup c false) (g:=cap c false ⊚ 𝟙 (strand c true))
  · exact Acts.event_left (acts_cup h.cv h.cj h.ov h.oj h.zv h.zj) rfl rfl h.ci h.oi
  · exact Acts.event_right (acts_cap h.cv h.ov) rfl rfl h.cj h.oj
  exact other_snake c false


theorem bend_up (h : CornerData σ y color K v i j c false true false)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (forward v i j s r false false a b)
      (context (wiresAt σ y color s) (Turn.power c false (K i)) (wiresAt σ y color r)) := by
  apply two_actions
    (f:=(cup c false ≫ (Turn.power c false (K i) ⊚ 𝟙 (strand c true))) ⊚ 𝟙 (strand c false))
    (g:=𝟙 (strand c false) ⊚ cap c false)
  · exact Acts.event_right (acts_birth h.ci h.cv h.oi h.ov h.zv) rfl rfl h.cj h.oj
  · exact Acts.event_left (acts_cap h.cj h.oj) rfl rfl h.ci h.oi
  exact snake_spin c false _

theorem both_down (h : CornerData σ y color K v i j c false false false)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (backward v i j s r false false a b)
      (context (wiresAt σ y color s) (Turn.power c false (K i)) (wiresAt σ y color r)) := by
  apply two_actions (f:=𝟙 (strand c false)) (g:=Turn.power c false (K i))
  · exact Acts.event (acts_straight h.cj h.oj h.zv) (by simp [farEvent,slot]) rfl
  · exact Acts.event (acts_pass h.cv h.ov) rfl rfl
  exact Category.id_comp _

theorem cap_up (h : CornerData σ y color K v i j c true true false)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (forward v i j s r true false a b)
      (context (wiresAt σ y color s) (cap c false) (wiresAt σ y color r)) := by
  apply two_actions (f:=𝟙 (strand c true) ⊚ 𝟙 (strand c false)) (g:=cap c false)
  · exact Acts.event_right (acts_straight h.ci h.oi h.zv) rfl rfl h.cj h.oj
  · exact Acts.event (acts_cap h.cj h.oj) (by simp [farEvent,slot]) rfl
  rw [both_id]
  exact Category.id_comp _

theorem cap_down (h : CornerData σ y color K v i j c true false false)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (backward v i j s r true false a b)
      (context (wiresAt σ y color s) (cap c false) (wiresAt σ y color r)) := by
  apply two_actions (f:=𝟙 (strand c true) ⊚ 𝟙 (strand c false)) (g:=cap c false)
  · exact Acts.event_left (acts_straight h.cj h.oj h.zv) rfl rfl h.ci h.oi
  · exact Acts.event (acts_cap h.cv h.ov) rfl rfl
  rw [both_id]
  exact Category.id_comp _

theorem cup_up (h : CornerData σ y color K v i j c false true true)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (forward v i j s r false true a b)
      (context (wiresAt σ y color s)
        (cup c false ≫ (Turn.power c false (K i) ⊚ 𝟙 (strand c true))) (wiresAt σ y color r)) := by
  apply two_actions (f:=cup c false ≫ (Turn.power c false (K i) ⊚ 𝟙 (strand c true)))
    (g:=𝟙 (strand c false) ⊚ 𝟙 (strand c true))
  · exact Acts.event (acts_birth h.ci h.cv h.oi h.ov h.zv) rfl rfl
  · exact Acts.event_left (acts_straight h.cv h.ov h.zj) rfl rfl h.ci h.oi
  rw [both_id]
  exact Category.comp_id _

theorem cup_down (h : CornerData σ y color K v i j c false false true)
    (s r : List V) (a b : ℝ) :
    Acts σ y color K (backward v i j s r false true a b)
      (context (wiresAt σ y color s)
        (cup c false ≫ (Turn.power c false (K i) ⊚ 𝟙 (strand c true))) (wiresAt σ y color r)) := by
  apply two_actions (f:=cup c false) (g:=Turn.power c false (K i) ⊚ 𝟙 (strand c true))
  · exact Acts.event (acts_cup h.cv h.cj h.ov h.oj h.zv h.zj) (by simp [farEvent,slot]) rfl
  · exact Acts.event_right (acts_pass h.cv h.ov) rfl rfl h.cj h.oj
  rfl

end CornerData

end LeanK6.Divisibility.Slabs
end

