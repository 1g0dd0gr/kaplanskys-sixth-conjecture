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
public import LeanK6.TensorNorms.SimpleObjects.MarkedCategory

@[expose] public section
noncomputable section

namespace LeanK6.Structure.Shape.WordCategory
open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust
open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {y : D.Entry F → K} {h : D.Coherent F y}

theorem emit_add {I J : Type} [Fintype I] [DecidableEq J] (f : I → J) (a b : I → K) (j : J) :
    emit f (fun i => a i + b i) j = emit f a j + emit f b j := by
  unfold emit
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : f i = j <;> simp [he]

theorem emit_smul {I J : Type} [Fintype I] [DecidableEq J] (f : I → J) (a : I → K) (r : K) (j : J) :
    emit f (fun i => r • a i) j = r • emit f a j := by
  unfold emit
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : f i = j <;> simp [he]

attribute [local implicit_reducible] copies Copies.product

instance : MonoidalPreadditive (WordCategory h) where
  whiskerLeft_zero {X Y Z} := funext (right_zero (route (0 : Y ⟶ Z)) (fun _ => rfl) X.word)
  zero_whiskerRight {X Y Z} := funext (left_zero (route (0 : Y ⟶ Z)) (fun _ => rfl) X.word)
  whiskerLeft_add {X Y Z} f g := by
    refine funext fun e => Matrix.ext fun j i => ?_
    rcases i with ⟨a,b,ia,ib,r⟩
    exact emit_add
      (fun l => (⟨a,b,ia,l,r⟩ : WordIx D F (X.word.tensor Z.word) e))
      (fun l => block f b l ib) (fun l => block g b l ib) j
  add_whiskerRight {X Y Z} f g := by
    refine funext fun e => Matrix.ext fun j i => ?_
    rcases i with ⟨a,b,ia,ib,r⟩
    exact emit_add
      (fun l => (⟨a,b,l,ib,r⟩ : WordIx D F (Z.word.tensor X.word) e))
      (fun l => block f a l ia) (fun l => block g a l ia) j

instance : MonoidalLinear K (WordCategory h) where
  whiskerLeft_smul X {Y Z} r f := by
    refine funext fun e => Matrix.ext fun j i => ?_
    rcases i with ⟨a,b,ia,ib,k⟩
    exact emit_smul
      (fun l => (⟨a,b,ia,l,k⟩ : WordIx D F (X.word.tensor Z.word) e))
      (fun l => block f b l ib) r j
  smul_whiskerRight r {Y Z} f X := by
    refine funext fun e => Matrix.ext fun j i => ?_
    rcases i with ⟨a,b,ia,ib,k⟩
    exact emit_smul
      (fun l => (⟨a,b,l,ib,k⟩ : WordIx D F (Z.word.tensor X.word) e))
      (fun l => block f a l ia) r j

theorem remove_unitors {𝒞 : Type} [Category 𝒞] {A B X Y Z : 𝒞} (l : X ≅ A) (r : Y ≅ A)
    (f : X ⟶ B) (g : B ⟶ Z) (k : Z ⟶ Y) (he : (((l.inv ≫ f) ≫ g) ≫ k) ≫ r.hom = 𝟙 A) :
    f ≫ g ≫ k = l.hom ≫ r.inv := by
  have hg := congrArg (fun w => l.hom ≫ w ≫ r.inv) he
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,
    Category.id_comp] using hg

def dual (X : WordCategory h) : WordCategory h := ⟨X.word.dual⟩

@[instance_reducible] def forwardPairing (X : WordCategory h) : ExactPairing X X.dual where
  coevaluation' := (cupLeft D F X.word).coeff y
  evaluation' := (capLeft D F X.word).coeff y
  coevaluation_evaluation' :=
    remove_unitors (ρ_ X.dual) (λ_ X.dual) _ _ _ (funext fun e => (h.left_dual X.word e).2)
  evaluation_coevaluation' :=
    remove_unitors (λ_ X) (ρ_ X) _ _ _ (funext fun e => (h.left_dual X.word e).1)

@[instance_reducible] def reversePairing (X : WordCategory h) : ExactPairing X.dual X where
  coevaluation' := (cup D F X.word).coeff y
  evaluation' := (cap D F X.word).coeff y
  coevaluation_evaluation' :=
    remove_unitors (ρ_ X) (λ_ X) _ _ _ (funext fun e => (h.right_dual X.word e).2)
  evaluation_coevaluation' :=
    remove_unitors (λ_ X.dual) (ρ_ X.dual) _ _ _ (funext fun e => (h.right_dual X.word e).1)

instance : RigidCategory (WordCategory h) where
  rightDual X := HasRightDual.mk X.dual (exact := X.forwardPairing)
  leftDual X := HasLeftDual.mk X.dual (exact := X.reversePairing)

end LeanK6.Structure.Shape.WordCategory
end
