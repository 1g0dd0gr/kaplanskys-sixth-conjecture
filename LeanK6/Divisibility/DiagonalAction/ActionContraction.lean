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
public import LeanK6.Divisibility.DiagonalAction.ActionTesting

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open LeanK6.TraceBounds.Stage LeanK6.Ultra LeanK6.PartialTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (P Q A : RepCat K H)
local notation "𝓒" => RepCat K H

def bendLeft (f : (dualRep P ⊗ P) ⊗ A ⟶ 𝟙_ 𝓒) : P ⊗ A ⟶ P :=
  (λ_ (P ⊗ A)).inv ≫
    leftCoev hs P ▷ (P ⊗ A) ≫
    (α_ P (dualRep P) (P ⊗ A)).hom ≫
    P ◁ (α_ (dualRep P) P A).inv ≫
    P ◁ f ≫ (ρ_ P).hom

def bendRight (g : P ⊗ (Q ⊗ dualRep Q) ⟶ P) : P ⊗ Q ⟶ P ⊗ Q :=
  (ρ_ (P ⊗ Q)).inv ≫
    (P ⊗ Q) ◁ rightCoev hs Q ≫
    (α_ (P ⊗ Q) (dualRep Q) Q).inv ≫
    (α_ P Q (dualRep Q)).hom ▷ Q ≫
    g ▷ Q

def bendInput : 𝓒 := (dualRep P ⊗ P) ⊗ (Q ⊗ dualRep Q)

def bendMap (R : bendInput P Q ⟶ 𝟙_ 𝓒) : P ⊗ Q ⟶ P ⊗ Q :=
  bendRight hs P Q (bendLeft hs P (Q ⊗ dualRep Q) R)

section Coordinates
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem left_contract (R : Matrix Unit ((V × V) × W) K) (u v : V) (a : W) :
    (Rep.shift K (Equiv.prodPUnit V) *
       ((1 : Matrix V V K) ⊗ₖ R) *
       ((1 : Matrix V V K) ⊗ₖ Rep.shift K (Equiv.prodAssoc V V W).symm) *
       Rep.shift K (Equiv.prodAssoc V V (V × W)) *
       (Rep.up K V ⊗ₖ (1 : Matrix (V × W) (V × W) K)) *
       Rep.shift K (Equiv.punitProd (V × W)).symm) u (v,a) = R () ((u,v),a) := by
  have e := RepCat.shift_kron (L := K) (Equiv.refl V) (Equiv.prodAssoc V V W).symm
  rw [RepCat.shift_refl] at e
  rw [e,Rep.mul_shift,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Rep.mul_shift,Rep.shift_mul]
  simp [Rep.up,Rep.down,Matrix.one_apply,ite_and]

theorem right_contract (R : Matrix V (V × W × W) K) (u v : V) (a b : W) :
    ((R ⊗ₖ (1 : Matrix W W K)) *
       (Rep.shift K (Equiv.prodAssoc V W W) ⊗ₖ (1 : Matrix W W K)) *
       Rep.shift K (Equiv.prodAssoc (V × W) W W).symm *
       ((1 : Matrix (V × W) (V × W) K) ⊗ₖ Rep.up K W) *
       Rep.shift K (Equiv.prodPUnit (V × W)).symm) (u,a) (v,b) = R u (v,b,a) := by
  have e := RepCat.shift_kron (L := K) (Equiv.prodAssoc V W W) (Equiv.refl W)
  rw [RepCat.shift_refl] at e
  rw [e,Rep.mul_shift,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Rep.mul_shift]
  simp [Rep.up,Rep.down,Matrix.one_apply,ite_and]

end Coordinates

theorem bendLeft_entry (f : (dualRep P ⊗ P) ⊗ A ⟶ 𝟙_ 𝓒) (u v : P.V) (a : A.V) :
    RepCat.mat (bendLeft hs P A f) u (v,a) = RepCat.mat f () ((u,v),a) :=
  left_contract (V := P.V) (W := A.V) (RepCat.mat f) u v a

theorem bendRight_entry (g : P ⊗ (Q ⊗ dualRep Q) ⟶ P) (u v : P.V) (a b : Q.V) :
    RepCat.mat (bendRight hs P Q g) (u,a) (v,b) = RepCat.mat g u (v,b,a) :=
  right_contract (V := P.V) (W := Q.V) (RepCat.mat g) u v a b

theorem bendMap_mat (R : bendInput P Q ⟶ 𝟙_ 𝓒) :
    RepCat.mat (bendMap hs P Q R) =
      Matrix.of fun r c : P.V × Q.V => RepCat.mat R () ((r.1,c.1),(c.2,r.2)) := by
  ext ⟨u,a⟩ ⟨v,b⟩
  exact (bendRight_entry hs P Q _ u v a b).trans (bendLeft_entry hs P _ R u v (b,a))

end LeanK6.Divisibility.DiagonalAction
end
