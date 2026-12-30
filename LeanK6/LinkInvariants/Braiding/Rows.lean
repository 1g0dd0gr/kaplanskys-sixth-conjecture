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

public import LeanK6.LinkInvariants.Braiding.Diagram

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

open MonoidalCategory

structure Row (C : Type) where
  act : List (C × Bool) → List (C × Bool)
  app (l) : act l = act [] ++ l

abbrev noneRow : Row C := ⟨id,fun _ => rfl⟩

abbrev join (x y : Row C) : Row C where
  act l := x.act (y.act l)
  app l := by rw [x.app (y.act l), y.app l, x.app (y.act []), List.append_assoc]

instance : One (Row C) := ⟨noneRow⟩
instance : Mul (Row C) := ⟨join⟩

abbrev strand (c : C) (o : Bool) : Row C := ⟨fun l => (c,o) :: l, fun _ => rfl⟩

abbrev pos (c : C) : Row C := strand c true
abbrev neg (c : C) : Row C := strand c false

def pack : List (C × Bool) → Row C
  | [] => 1
  | (c,o)::l => strand c o * pack l

theorem pack_act (l r : List (C × Bool)) : (pack l).act r = l ++ r := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change u :: (pack l).act r = u :: (l ++ r)
    rw [ih]

def cells (x : Row C) := x.act []

theorem row_ext {x y : Row C} (h : x.act = y.act) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem pack_cells (x : Row C) : pack (cells x) = x := by
  cases x with
  | mk f hf =>
    apply row_ext
    have e : (pack (f [])).act = f := by
      funext l
      rw [pack_act,← hf]
    exact e

@[elab_as_elim]
theorem rows {P : Row C → Prop} (x : Row C) (empty : P 1)
    (cons : ∀ c o y, P y → P (strand c o * y)) : P x := by
  rw [← pack_cells x]
  induction cells x with
  | nil => exact empty
  | cons u l ih => exact cons u.1 u.2 (pack l) ih

def bracket : List (C × Bool) → Ends C
  | [] => .empty
  | (c,o)::l => .beside (.strand c o) (bracket l)

abbrev obj (x : Row C) := bracket (cells x)

theorem obj_unit : obj (1 : Row C) = 𝟙_ (Ends C) := rfl
theorem obj_cons (c : C) (o : Bool) (x : Row C) :
    obj (strand c o * x) = Ends.strand c o ⊗ obj x := rfl

def flatten : Ends C → Row C
  | .empty => 1
  | .strand c o => strand c o
  | .beside a b => flatten a * flatten b

def glueList : ∀ (l : List (C × Bool)) (y : Row C),
    (bracket l ⊗ obj y) ≅ bracket (l ++ cells y)
  | [], y => λ_ (obj y)
  | (c,o)::l, y => α_ (Ends.strand c o) (bracket l) (obj y) ≪≫
      whiskerLeftIso (Ends.strand c o) (glueList l y)

theorem obj_append (x y : Row C) : bracket (cells x ++ cells y) = obj (x*y) :=
  congrArg bracket (x.app _).symm

def glue (x y : Row C) : (obj x ⊗ obj y) ≅ obj (x*y) :=
  glueList (cells x) y ≪≫ eqToIso (obj_append x y)

theorem glue_nil (y : Row C) : (glue 1 y).hom = (λ_ (obj y)).hom := by
  change (λ_ (obj y)).hom ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem whisker_eq (a : Ends C) {x y : Ends C} (h : x = y) :
    a ◁ (eqToHom h) = eqToHom (congrArg (fun t => a ⊗ t) h) := by
  cases h
  simp

theorem glue_cons (c : C) (o : Bool) (x y : Row C) :
    (glue (strand c o * x) y).hom =
      (α_ (Ends.strand c o) (obj x) (obj y)).hom ≫
        (Ends.strand c o) ◁ (glue x y).hom := by
  let a := Ends.strand c o
  let h := obj_append x y
  have he := whisker_eq a h
  change ((α_ a (obj x) (obj y)).hom ≫ a ◁ (glueList (cells x) y).hom) ≫
      eqToHom (congrArg (fun t => a ⊗ t) h) =
    (α_ a (obj x) (obj y)).hom ≫ a ◁ ((glueList (cells x) y).hom ≫ eqToHom h)
  erw [Category.assoc,whiskerLeft_comp,he]

theorem glue_right (x : Row C) : (glue x 1).hom = (ρ_ (obj x)).hom := by
  induction x using rows with
  | empty =>
    rw [glue_nil]
    change (λ_ (𝟙_ (Ends C))).hom = (ρ_ (𝟙_ (Ends C))).hom
    monoidal
  | cons c o x ih =>
    rw [glue_cons, ih]
    change (α_ _ _ (𝟙_ (Ends C))).hom ≫ _ = (ρ_ (Ends.strand c o ⊗ obj x)).hom
    monoidal

theorem glue_assoc (x y z : Row C) :
    (glue x y).hom ▷ (obj z) ≫ (glue (x*y) z).hom =
      (α_ (obj x) (obj y) (obj z)).hom ≫ obj x ◁ (glue y z).hom ≫ (glue x (y*z)).hom := by
  induction x using rows with
  | empty =>
    rw [glue_nil,glue_nil]
    change (λ_ (obj y)).hom ▷ obj z ≫ (glue y z).hom =
      (α_ (𝟙_ (Ends C)) (obj y) (obj z)).hom ≫ (𝟙_ (Ends C)) ◁ (glue y z).hom ≫ _
    monoidal
  | cons c o x ih =>
    let a := Ends.strand c o
    have h : (glue (strand c o * x * y) z).hom =
        (α_ a (obj (x*y)) (obj z)).hom ≫ a ◁ (glue (x*y) z).hom := glue_cons c o (x*y) z
    rw [h,glue_cons,glue_cons]
    calc
      _ = (α_ (a ⊗ obj x) (obj y) (obj z)).hom ≫
          (α_ a (obj x) (obj y ⊗ obj z)).hom ≫ a ◁
            ((α_ (obj x) (obj y) (obj z)).inv ≫
             (glue x y).hom ▷ (obj z) ≫ (glue (x*y) z).hom) := by
        monoidal
      _ = _ := by
        rw [ih]
        monoidal

end LeanK6.Divisibility.Braiding
end
