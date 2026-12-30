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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Tensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Realization of over- and under-crossings in the signed calculus -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
open Pos Sector
namespace Grid
variable {ρ T} {hs : Function.Involutive (antipode K (A:=J))}
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (A : Grid ρ T hs X) (B : Grid ρ T hs Y) (C : Grid ρ T hs Z) (D : Grid ρ T hs W)
variable [CharZero K] [∀ i, NeZero (d i)]

open Rep
variable (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

structure Interchange : Prop where
  over : (A.tensor B).Map (B.tensor A) (crossing P Q T)
  under : (A.tensor B).Map (B.tensor A) (crossing P Q (T.reverse hs))
  over' : (B.tensor A).Map (A.tensor B) (crossing Q P T)
  under' : (B.tensor A).Map (A.tensor B) (crossing Q P (T.reverse hs))

theorem Interchange.unit : (empty T ρ hs).Interchange B (Rep.unit K J) Q := by
  have e : Equiv.prodComm Unit Y = (Equiv.punitProd Y).trans (Equiv.prodPUnit Y).symm := by
    ext ⟨u,y⟩ <;> rfl
  have e' : Equiv.prodComm Y Unit = (Equiv.prodPUnit Y).trans (Equiv.punitProd Y).symm := by
    ext ⟨y,u⟩ <;> rfl
  constructor
  · rw [crossing_unit,e]; exact (Map.left B).seq (Map.right' B)
  · rw [crossing_unit,e]; exact (Map.left B).seq (Map.right' B)
  · rw [crossing_unit',e']; exact (Map.right B).seq (Map.left' B)
  · rw [crossing_unit',e']; exact (Map.right B).seq (Map.left' B)

theorem Interchange.plain (T : Crossing K J) (ρ : J ≃ₐ[K] SplitAlg K d)
    (hs : Function.Involutive S) (x y : Pos n) :
    (plus T ρ hs x).Interchange (plus T ρ hs y) (act ρ x) (act ρ y) := by
  have step : ∀ (u v : Pos n) (f : Mat d K (u*v) (v*u)), Plain ρ T f →
      ((plus T ρ hs u).tensor (plus T ρ hs v)).Map
      ((plus T ρ hs v).tensor (plus T ρ hs u)) f := by
    intro u v f hf
    have h := (pp T ρ hs u v).1.trans ((posMap T ρ hs hf.pos).trans (pp T ρ hs v u).2)
    simpa only [Matrix.mul_one,Matrix.one_mul] using h
  exact ⟨step x y _ (Plain.over x y),step x y _ (Plain.under hs x y),
    step y x _ (Plain.over y x),step y x _ (Plain.under hs y x)⟩

theorem twice (T : Crossing K J) (hs : Function.Involutive S) :
    crossing P Q ((T.reverse hs).reverse hs) = crossing P Q T := by
  calc
    _ = crossing P Q ((T.reverse hs).reverse hs) *
        (crossing Q P (T.reverse hs) * crossing P Q T) := by rw [cross_inverse,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,cross_inverse,Matrix.one_mul]

variable {A B C D P Q R U} {A' : Grid ρ T hs X} {B' : Grid ρ T hs Y}

theorem Interchange.swap (h : A.Interchange B P Q) : B.Interchange A Q P :=
  ⟨h.over',h.under',h.over,h.under⟩

theorem Interchange.dual (h : A.Interchange B P Q) (ha : A.Duality A') :
    A'.Interchange B (Rep.dual P) Q := by
  constructor
  · convert h.under'.turnL ha using 1
    ext ⟨y,x⟩ ⟨a,b⟩; exact crossed_dual T Q P hs y b x a
  · convert h.over'.turnL ha using 1
    ext ⟨y,x⟩ ⟨a,b⟩; rw [crossed_dual _ Q P hs,twice]; rfl
  · convert h.under.turnR ha using 1
    ext ⟨y,x⟩ ⟨a,b⟩; rw [← twice Q (Rep.dual P) T hs]
    exact flipOut_eq (T.reverse hs) Q P hs x a y b
  · convert h.over.turnR ha using 1
    ext ⟨y,x⟩ ⟨a,b⟩; exact flipOut_eq T Q P hs x a y b

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Tensor products and the two hexagons on signed grids -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
open Pos Sector
namespace Grid
variable {ρ T} {hs : Function.Involutive (antipode K (A:=J))}
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (A : Grid ρ T hs X) (B : Grid ρ T hs Y) (C : Grid ρ T hs Z) (D : Grid ρ T hs W)
variable [CharZero K] [∀ i, NeZero (d i)]

open Rep
variable (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

variable {A B C D P Q R U} {A' : Grid ρ T hs X} {B' : Grid ρ T hs Y}

theorem Map.hexL {V : Crossing K J} (h : (A.tensor C).Map (C.tensor A) (crossing P R V))
    (k : (B.tensor C).Map (C.tensor B) (crossing Q R V)) :
    ((A.tensor B).tensor C).Map (C.tensor (A.tensor B)) (crossing (pair P Q) R V) := by
  have m := (Map.assoc A B C).trans (((k.tensorLeft A).trans
    ((Map.assoc' A C B).trans (h.tensorRight B))).trans (Map.assoc C A B))
  convert m using 1
  ext ⟨z,x,y⟩ ⟨⟨a,b⟩,c⟩
  rw [cross_pair_left,mul_shift,shift_mul,Matrix.mul_apply]
  simp [Fintype.sum_prod_type,mul_shift,Matrix.one_apply,ite_mul,mul_ite]

theorem Map.hexR {V : Crossing K J} (h : (A.tensor B).Map (B.tensor A) (crossing P Q V))
    (k : (A.tensor C).Map (C.tensor A) (crossing P R V)) :
    (A.tensor (B.tensor C)).Map ((B.tensor C).tensor A) (crossing P (pair Q R) V) := by
  have m := (Map.assoc' A B C).trans (((h.tensorRight C).trans
    ((Map.assoc B A C).trans (k.tensorLeft B))).trans (Map.assoc' B C A))
  convert m using 1
  ext ⟨⟨y,z⟩,x⟩ ⟨a,b,c⟩
  rw [cross_pair_right,mul_shift,shift_mul,Matrix.mul_apply]
  simp [Fintype.sum_prod_type,mul_shift,Matrix.one_apply,ite_mul,mul_ite]

theorem Interchange.tensor (h : A.Interchange C P R) (k : B.Interchange C Q R) :
    (A.tensor B).Interchange C (pair P Q) R :=
  ⟨h.over.hexL k.over,h.under.hexL k.under,h.over'.hexR k.over',h.under'.hexR k.under'⟩

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Compatibility of crossings with direct sums -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
open Pos Sector
namespace Grid
variable {ρ T} {hs : Function.Involutive (antipode K (A:=J))}
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (A : Grid ρ T hs X) (B : Grid ρ T hs Y) (C : Grid ρ T hs Z) (D : Grid ρ T hs W)
variable [CharZero K] [∀ i, NeZero (d i)]

open Rep
variable (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

variable (F : ∀ i, Grid ρ T hs (H i)) (P₀ : ∀ i,J →ₐ[K] Matrix (H i) (H i) K)

theorem sigma_left (f : ι → Matrix X X K) (g : Matrix Y Y K) :
    (∑ i, f i ⊗ₖ g) = (∑ i,f i) ⊗ₖ g := by
  ext a b; simp [Matrix.sum_apply,Finset.sum_mul]

theorem sigma_right (f : ι → Matrix X X K) (g : Matrix Y Y K) :
    (∑ i,g ⊗ₖ f i) = g ⊗ₖ (∑ i,f i) := by
  ext a b; simp [Matrix.sum_apply,Finset.mul_sum]

theorem Map.sumL {V : Crossing K J} (h : ∀ i, ((F i).tensor B).Map (B.tensor (direct F))
    ((1 ⊗ₖ Rep.inj K H i) * crossing (P₀ i) Q V)) :
    ((direct F).tensor B).Map (B.tensor (direct F)) (crossing (Rep.direct P₀) Q V) := by
  have he : crossing (Rep.direct P₀) Q V =
      ∑ i, (1 ⊗ₖ Rep.inj K H i) * crossing (P₀ i) Q V * ((Rep.inj K H i)ᵀ ⊗ₖ 1) := by
    simp_rw [← natural V _ _ Q Q (Rep.inc P₀ _) (identity Q)]
    simp only [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_sum,
      sigma_left,inj_total,Matrix.one_kronecker_one,Matrix.mul_one]
  rw [he]
  exact Map.sum _ _ fun i => ((Map.proj F i).tensorRight B).trans (h i)

theorem Map.sumR {V : Crossing K J} (h : ∀ i, (B.tensor (F i)).Map ((direct F).tensor B)
    ((Rep.inj K H i ⊗ₖ 1) * crossing Q (P₀ i) V)) :
    (B.tensor (direct F)).Map ((direct F).tensor B) (crossing Q (Rep.direct P₀) V) := by
  have he : crossing Q (Rep.direct P₀) V =
      ∑ i, (Rep.inj K H i ⊗ₖ 1) * crossing Q (P₀ i) V * (1 ⊗ₖ (Rep.inj K H i)ᵀ) := by
    simp_rw [← natural V Q Q _ _ (identity Q) (Rep.inc P₀ _)]
    simp only [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_sum,
      sigma_right,inj_total,Matrix.one_kronecker_one,Matrix.mul_one]
  rw [he]
  exact Map.sum _ _ fun i => ((Map.proj F i).tensorLeft B).trans (h i)

variable {B F P₀ Q}

theorem Interchange.direct (h : ∀ i, (F i).Interchange B (P₀ i) Q) :
    (Grid.direct F).Interchange B (Rep.direct P₀) Q := by
  constructor
  · exact Map.sumL B Q F P₀ fun i => (h i).over.trans ((Map.inj F i).tensorLeft B)
  · exact Map.sumL B Q F P₀ fun i => (h i).under.trans ((Map.inj F i).tensorLeft B)
  · exact Map.sumR B Q F P₀ fun i => (h i).over'.trans ((Map.inj F i).tensorRight B)
  · exact Map.sumR B Q F P₀ fun i => (h i).under'.trans ((Map.inj F i).tensorRight B)

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
