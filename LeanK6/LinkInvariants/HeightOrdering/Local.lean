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
public import LeanK6.LinkInvariants.HeightOrdering.Around

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Primitive block label adjusted)

variable {a b x y : Row C}

def ShowsAction (u : Bool) (f : a ⟶ b) (g : x ⟶ y) : Prop :=
  if u then Matches f g else Matches f (𝟙 a)

theorem ShowsAction.on {f : a ⟶ b} {g : x ⟶ y} {u : Bool}
    (h : ShowsAction u f g) (hu : u = true) : Matches f g := by
  subst u
  exact h

theorem ShowsAction.off {f : a ⟶ b} {g : x ⟶ y} {u : Bool}
    (h : ShowsAction u f g) (hu : u = false) : Matches f (𝟙 a) := by
  subst u
  exact h

theorem liftBirth (f : (1 : Row C) ⟶ a * b) (i j : ℤ) (h : i = j) :
    ∃ p : Diagram .empty (.join (.atom i a) (.atom j b)),
      ∀ P : Mask, ShowsAction (P i && P j) (p.eval P) f := by
  subst j
  refine ⟨.stack (.start i) (.stack (.single i f) (.split i a b)), ?_⟩
  intro P
  change ShowsAction (P i && P i) (create (P i) ≫ choose f (P i) ≫ expand a b (P i)) f
  cases P i
  · exact Matches.of_eq (by
      change (𝟙 (1 : Row C) ≫ 𝟙 1 ≫ 𝟙 1) = 𝟙 1
      simp)
  · exact Matches.of_eq (by
      change (𝟙 (1 : Row C) ≫ f ≫ 𝟙 (a*b)) = f
      simp)

theorem liftDeath (f : a * b ⟶ (1 : Row C)) (i j : ℤ) (h : i = j) :
    ∃ p : Diagram (.join (.atom i a) (.atom j b)) .empty,
      ∀ P : Mask, ShowsAction (P i && P j) (p.eval P) f := by
  subst j
  refine ⟨.stack (.merge i a b) (.stack (.single i f) (.stop i)), ?_⟩
  intro P
  change ShowsAction (P i && P i) (collapse a b (P i) ≫ choose f (P i) ≫ erase (P i)) f
  cases P i
  · exact Matches.of_eq (by
      change (𝟙 (1 : Row C) ≫ 𝟙 1 ≫ 𝟙 1) = 𝟙 1
      simp)
  · exact Matches.of_eq (by
      change (𝟙 (a*b) ≫ f ≫ 𝟙 (1 : Row C)) = f
      simp)

theorem liftPass (f : a ⟶ b) (i j : ℤ) (h : i = j) :
    ∃ p : Diagram (.atom i a) (.atom j b),
      ∀ P : Mask, ShowsAction (P i && P j) (p.eval P) f := by
  subst j
  refine ⟨.single i f, ?_⟩
  intro P
  change ShowsAction (P i && P i) (choose f (P i)) f
  cases P i <;> exact Matches.refl _

theorem eval_swap (a b : Row C) (i j : ℤ) (s : Bool) (h : HigherOver i j s) (P : Mask) :
    ShowsAction (P i && P j) ((Diagram.swap i j a b s h).eval P) (cross s a b) := by
  change ShowsAction (P i && P j) (cross s (keep a (P i)) (keep b (P j))) (cross s a b)
  cases P i <;> cases P j
  · exact Matches.of_eq (nil_cross s (1 : Row C))
  · exact Matches.of_eq (nil_cross s b)
  · exact Matches.of_eq (cross_nil s a)
  · exact Matches.refl _

variable {V : Type*} {σ : Equiv.Perm V} {Y : V → ℝ} {color : V → C}
    {depth : V → ℤ} {m : Move V}

theorem liftPrimitive (k : V → ℤ) {p} (hp : Primitive σ Y color m p)
    (hm : Respects depth m) :
    ∃ D : Diagram (blockPort (label σ Y color) depth m.src)
        (blockPort (label σ Y color) depth m.tgt),
      ∀ P : Mask, ShowsAction (selected depth P m) (D.eval P)
        (translate (adjusted (label σ Y color) k m p)) := by
  cases hp with
  | cup v i j inc hc ho =>
    exact liftBirth (a := flatten (label σ Y color i)) (b := flatten (label σ Y color j))
      (translate (adjusted (label σ Y color) k (.birth v i j) (LinkPosition.drawCup hc ho)))
      _ _ hm
  | cap v i j inc hc ho =>
    exact liftDeath (a := flatten (label σ Y color i)) (b := flatten (label σ Y color j))
      (translate (adjusted (label σ Y color) k (.death v i j) (LinkPosition.drawCap hc ho)))
      _ _ hm
  | straight v i j inc hc ho =>
    exact liftPass
      (translate (adjusted (label σ Y color) k (.pass v i j) (LinkPosition.drawPass hc ho)))
      _ _ hm
  | over i j =>
    refine ⟨.swap (depth i) (depth j) (flatten (label σ Y color i))
      (flatten (label σ Y color j)) true hm, ?_⟩
    intro P
    change ShowsAction _ _ (translate (.over (label σ Y color i) (label σ Y color j)))
    rw [Braiding.positive]
    exact eval_swap _ _ _ _ _ hm P
  | under i j =>
    refine ⟨.swap (depth i) (depth j) (flatten (label σ Y color i))
      (flatten (label σ Y color j)) false hm, ?_⟩
    intro P
    change ShowsAction _ _ (translate (.under (label σ Y color i) (label σ Y color j)))
    rw [Braiding.negative]
    exact eval_swap _ _ _ _ _ hm P

end LeanK6.Divisibility.Layering
end

