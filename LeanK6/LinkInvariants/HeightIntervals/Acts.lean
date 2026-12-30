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

public import LeanK6.LinkInvariants.HeightIntervals.TwoEvents
public import LeanK6.LinkInvariants.HeightIntervals.Single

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

variable {U W T U' W' : Row C} {f : U ⟶ W} {e : Event V} {m : Move V}

def Acts (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (K : V → ℤ)
    (es : List (Event V)) {U W : Row C} (f : U ⟶ W) : Prop :=
  ∀ ⦃s r : List V⦄ ⦃p⦄, Picture σ y color K es s r p → Matches (translate p) f

theorem Acts.stack {g : W ⟶ T} (h : Acts σ y color K es f)
    (k : Acts σ y color K fs g) : Acts σ y color K (es ++ fs) (f ≫ g) := by
  intro s t p a
  obtain ⟨u,b,c,hb,hc,e⟩ := a.split
  rw [translate_eq e,Braiding.stack]
  exact (h hb).stack (k hc)

theorem Acts.change {g : U' ⟶ W'} (h : Acts σ y color K es f)
    (e : Matches f g) : Acts σ y color K es g := fun _ _ _ a => (h a).trans e

theorem Acts.eq {g : U ⟶ W} (h : Acts σ y color K es f) (e : f = g) :
    Acts σ y color K es g := h.change (.of_eq e)

theorem Acts.primitive (h : Acts σ y color K [bare m] f) {g} (p : Primitive σ y color m g) :
    Matches (translate (adjusted (label σ y color) K m g)) f := by
  have a := h (.step (bare m) p (.wires _))
  rw [Braiding.stack,Braiding.wires,Category.comp_id] at a
  exact (at_bare _ _ _).symm.trans a

theorem Acts.event (h : Acts σ y color K [bare e.move] f)
    (l : wiresAt σ y color e.left = U') (r : wiresAt σ y color e.right = W') :
    Acts σ y color K [e] (context U' f W') := by
  intro _ _ _ a
  cases a with
  | step _ act rest =>
    cases rest
    rw [Braiding.stack,Braiding.wires,Category.comp_id]
    exact (translate_surround _ _ _).trans ((h.primitive act).context l r)

theorem wiresAt_append (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (s r : List V) :
    wiresAt σ y color (s ++ r) = wiresAt σ y color s * wiresAt σ y color r := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (fun w => strandAt σ y color i * w) ih

theorem Acts.event_left (h : Acts σ y color K [bare e.move] f) (l : e.left = s ++ [i])
    (r : e.right = s') {c : C} {o : Bool} (hi : color i = c) (ui : up σ y i = o) :
    Acts σ y color K [e] (context (wiresAt σ y color s) (𝟙 (strand c o) ⊚ f) (wiresAt σ y color s')) := by
  have a : wiresAt σ y color e.left = wiresAt σ y color s * strand c o := by
    subst c o
    rw [l,wiresAt_append]
    rfl
  apply (h.event a (congrArg (wiresAt σ y color) r)).eq
  rw [context,context,← both_id,both_assoc,both_assoc]

theorem Acts.event_right (h : Acts σ y color K [bare e.move] f) (l : e.left = s)
    (r : e.right = j :: s') {c : C} {o : Bool} (hj : color j = c) (uj : up σ y j = o) :
    Acts σ y color K [e] (context (wiresAt σ y color s) (f ⊚ 𝟙 (strand c o)) (wiresAt σ y color s')) := by
  have a : wiresAt σ y color e.right = strand c o * wiresAt σ y color s' := by
    subst c o
    rw [r]
    rfl
  apply (h.event (congrArg (wiresAt σ y color) l) a).eq
  rw [context,context,← both_id,both_assoc]

theorem context_stack (l r : Row C) (f : U ⟶ W) (g : W ⟶ T) :
    context l f r ≫ context l g r = context l (f ≫ g) r := by
  simp only [context,both_comp,Category.id_comp]

theorem two_actions {g : W ⟶ T} {k : U ⟶ T} {d : Event V}
    (a : Acts σ y color K [e] (context U' f W'))
    (b : Acts σ y color K [d] (context U' g W')) (eq : f ≫ g = k) :
    Acts σ y color K [e,d] (context U' k W') :=
  (a.stack b).eq ((context_stack ..).trans (congrArg (fun w => context U' w W') eq))

variable {c : C} {o : Bool}

theorem acts_pass (hi : color i = c) (ui : up σ y i = o) :
    Acts σ y color K [bare (.pass v i j)] (Turn.power c o (K j)) := by
  intro s r p a
  obtain ⟨rfl,rfl,_⟩ := on_step a
  exact compare_pass hi ui a

theorem acts_straight (hi : color i = c) (ui : up σ y i = o) (hj : K j = 0) :
    Acts σ y color K [bare (.pass v i j)] (𝟙 (strand c o)) :=
  (acts_pass hi ui).eq (by rw [hj,Turn.zero])

theorem acts_cap (hj : color j = c) (uj : up σ y j = o) :
    Acts σ y color K [bare (.death v i j)] (cap c o) := by
  intro s r p a
  obtain ⟨rfl,rfl,_⟩ := on_step a
  exact compare_death hj uj a

theorem acts_birth (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = !o) (zj : K j = 0) :
    Acts σ y color K [bare (.birth v i j)]
      (cup c o ≫ (Turn.power c o (K i) ⊚ 𝟙 (strand c (!o)))) := by
  intro s r p a
  obtain ⟨rfl,rfl,_⟩ := on_step a
  have h := compare_birth hi hj ui uj a
  rw [zj,Turn.zero] at h
  exact h

theorem acts_cup (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = !o) (zi : K i = 0) (zj : K j = 0) :
    Acts σ y color K [bare (.birth v i j)] (cup c o) :=
  (acts_birth hi hj ui uj zj).eq (by rw [zi,Turn.zero,both_id,Category.comp_id])

end LeanK6.Divisibility.Slabs
end

