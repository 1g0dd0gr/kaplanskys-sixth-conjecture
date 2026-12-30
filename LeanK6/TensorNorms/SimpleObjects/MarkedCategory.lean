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
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureCoherence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

@[expose] public section
noncomputable section

namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust LeanK6.Closure
open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {y : D.Entry F → K}

structure WordCategory (h : D.Coherent F y) where
  word : W S

namespace WordCategory
variable {h : D.Coherent F y}

abbrev Blocks (X Y : WordCategory h) :=
  ∀ e, Matrix (WordIx D F Y.word e) (WordIx D F X.word e) K

instance : Category (WordCategory h) where
  Hom := Blocks
  id _ _ := 1
  comp f g e := g e * f e
  id_comp _ := funext fun _ => Matrix.mul_one _
  comp_id _ := funext fun _ => Matrix.one_mul _
  assoc _ _ _ := funext fun _ => (Matrix.mul_assoc _ _ _).symm

instance : Preadditive (WordCategory h) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Blocks X Y))
  add_comp _ _ _ _ _ _ := funext fun _ => Matrix.mul_add _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Matrix.add_mul _ _ _

instance : Linear K (WordCategory h) where
  homModule X Y := inferInstanceAs (Module K (Blocks X Y))
  smul_comp _ _ _ r f g := funext fun e => Matrix.mul_smul (g e) r (f e)
  comp_smul _ _ _ f r g := funext fun e => Matrix.smul_mul r (g e) (f e)

def block {X Y : WordCategory h} (f : X ⟶ Y) : Blocks X Y := f

def route {X Y : WordCategory h} (f : X ⟶ Y) : WordRoute (K := K) D F X.word Y.word where
  coeff _ := block f
  regular _ := reg_matrix _

def pair (X Y : WordCategory h) : WordCategory h := ⟨X.word.tensor Y.word⟩

instance : MonoidalCategoryStruct (WordCategory h) where
  tensorObj := pair
  whiskerLeft X {_ _} f := ((route f).right X.word).coeff y
  whiskerRight f Y := ((route f).left Y.word).coeff y
  tensorUnit := ⟨.unit⟩
  associator X Y Z :=
    ⟨(forward D F X.word Y.word Z.word).coeff y,
     (backward D F X.word Y.word Z.word).coeff y,
     funext fun e => (h.assoc X.word Y.word Z.word e).1,
     funext fun e => (h.assoc X.word Y.word Z.word e).2⟩
  leftUnitor X :=
    ⟨(leftOut D F X.word).coeff y,(leftIn D F X.word).coeff y,
     funext fun e => (h.left_unit X.word e).1,funext fun e => (h.left_unit X.word e).2⟩
  rightUnitor X :=
    ⟨(rightOut D F X.word).coeff y,(rightIn D F X.word).coeff y,
     funext fun e => (h.right_unit X.word e).1,funext fun e => (h.right_unit X.word e).2⟩

instance : MonoidalCategory (WordCategory h) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    have l : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := funext (h.natural.left_refl X.word Y.word)
    have r : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := funext (h.natural.right_refl X.word Y.word)
    change (𝟙 X ▷ Y) ≫ (X ◁ 𝟙 Y) = _
    rw [l,r,Category.id_comp]
  tensorHom_comp_tensorHom f g i j :=
    funext (h.natural.tensor_comp (route f) (route g) (route i) (route j))
  whiskerLeft_id X Y := funext (h.natural.right_refl X.word Y.word)
  id_whiskerRight X Y := funext (h.natural.left_refl X.word Y.word)
  associator_naturality f g i := funext (h.natural.assoc (route f) (route g) (route i))
  leftUnitor_naturality f := funext (h.natural.left (route f))
  rightUnitor_naturality f := funext (h.natural.right (route f))
  pentagon A B C E := funext fun e =>
    (Matrix.mul_assoc _ _ _).trans (h.pentagon A.word B.word C.word E.word e).symm
  triangle X Y := funext (h.triangle X.word Y.word)

instance : BraidedCategory (WordCategory h) where
  braiding X Y :=
    ⟨(WordRoute.braid D F X.word Y.word).coeff y,(unbraid D F X.word Y.word).coeff y,
     funext fun e => (h.braid X.word Y.word e).1,funext fun e => (h.braid X.word Y.word e).2⟩
  braiding_naturality_right X {_ _} f := funext (h.natural.braid_right X.word (route f))
  braiding_naturality_left f X := funext (h.natural.braid_left (route f) X.word)
  hexagon_forward X Y Z := funext fun e =>
    (Matrix.mul_assoc _ _ _).trans
      ((h.hexagon_right X.word Y.word Z.word e).trans (Matrix.mul_assoc _ _ _).symm)
  hexagon_reverse X Y Z := funext fun e =>
    (Matrix.mul_assoc _ _ _).trans
      ((h.hexagon_left X.word Y.word Z.word e).trans (Matrix.mul_assoc _ _ _).symm)

end WordCategory
end LeanK6.Structure.Shape
end
