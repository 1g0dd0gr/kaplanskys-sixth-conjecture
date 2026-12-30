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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Moves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

abbrev Movie (a b : Row C) := Quot (@Agrees C a b)

def showRaw (f : Raw C a b) : Movie a b := Quot.mk _ f

def follow (f : Movie a b) (g : Movie b c) : Movie a c :=
  Quot.lift₂ (fun p q => showRaw (p ≫ₚ q))
    (fun _ _ _ h => Quot.sound (.seq (.refl _) h))
    (fun _ _ _ h => Quot.sound (.seq h (.refl _))) f g

scoped instance : Category (Row C) where
  Hom := Movie
  id a := showRaw (.idle a)
  comp := follow
  id_comp := by rintro a b ⟨f⟩; exact Quot.sound (.start f)
  comp_id := by rintro a b ⟨f⟩; exact Quot.sound (.stop f)
  assoc := by rintro a b c d ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quot.sound (.assoc f g h)

def movie (f : Raw C a b) : a ⟶ b := showRaw f

theorem raw_eq (f g : Raw C a b) : movie f = movie g ↔ Agrees f g := by
  let R : Setoid (Raw C a b) := ⟨Agrees,Agrees.refl,Agrees.symm,Agrees.trans⟩
  exact ⟨fun h => @Quotient.exact _ R f g h,fun h => Quot.sound h⟩

theorem movie_idle (x : Row C) : movie (.idle x) = 𝟙 x := rfl

theorem movie_seq (f : Raw C a b) (g : Raw C b c) : movie (f ≫ₚ g) = movie f ≫ movie g := rfl

def extend (l r : Row C) (f : a ⟶ b) : l*a*r ⟶ l*b*r :=
  Quot.lift (fun p => showRaw (pad l r p)) (fun _ _ h => Quot.sound (.pad l r h)) f

theorem extend_id (l r x : Row C) : extend l r (𝟙 x) = 𝟙 (l*x*r) := rfl

theorem extend_movie (l r : Row C) (f : Raw C a b) : extend l r (movie f) = movie (pad l r f) :=
  rfl

theorem extend_seq (l r : Row C) (f : a ⟶ b) (g : b ⟶ c) :
    extend l r (f ≫ g) = extend l r f ≫ extend l r g := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  rfl

theorem extend_twice (l r m n : Row C) (f : a ⟶ b) :
    extend l r (extend m n f) = extend (l*m) (n*r) f := by
  obtain ⟨f⟩ := f
  exact congrArg movie (pad_pad l r m n f)

theorem extend_one (f : a ⟶ b) : extend 1 1 f = f := by
  obtain ⟨f⟩ := f
  exact congrArg movie (pad_one f)

def act (i : Step C a b) : a ⟶ b := movie (.play 1 i 1)

@[elab_as_elim]
theorem movies {P : ∀ {a b : Row C}, (a ⟶ b) → Prop} (f : a ⟶ b)
    (idle : ∀ a, P (𝟙 a))
    (beat : ∀ {a b} (l : Row C) (i : Step C a b) (r : Row C), P (extend l r (act i)))
    (seq : ∀ {a b c : Row C} (f : a ⟶ b) (g : b ⟶ c), P f → P g → P (f ≫ g)) :
    P f := by
  revert f
  rintro ⟨f⟩
  induction f with
  | idle => exact idle _
  | play l i r => exact beat l i r
  | seq f g ih ik => exact seq (movie f) (movie g) (ih (movie f)) (ik (movie g))

theorem distant (i : Step C a b) (j : Step C c d) (l m r : Row C) :
    extend l (m*c*r) (act i) ≫ extend (l*b*m) r (act j) =
      extend (l*a*m) r (act j) ≫ extend l (m*d*r) (act i) :=
  Quot.sound (Agrees.pad l r (.move (.distant i j m)))

@[reassoc] theorem interchange (f : a ⟶ b) (g : c ⟶ d) :
    extend 1 c f ≫ extend b 1 g = extend a 1 g ≫ extend 1 d f := by
  induction f using movies with
  | idle => erw [extend_id,extend_id,Category.comp_id,Category.id_comp]
  | seq f h i j =>
    rw [extend_seq,extend_seq,Category.assoc,j,← Category.assoc,i,Category.assoc]
  | beat l i r =>
    induction g using movies with
    | idle => erw [extend_id,extend_id,Category.comp_id,Category.id_comp]
    | seq g h j k =>
      rw [extend_seq,extend_seq,← Category.assoc,j,Category.assoc,k,Category.assoc]
    | beat m j n =>
      rw [extend_twice,extend_twice,extend_twice,extend_twice]
      exact distant i j l (r*m) n

end LeanK6.Divisibility.Movies
end

