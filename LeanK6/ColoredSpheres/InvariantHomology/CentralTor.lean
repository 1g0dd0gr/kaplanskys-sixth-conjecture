/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Compute Tor over the commutative enveloping algebra by its ordinary bar resolution.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Assoc

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

namespace Complex
variable {R : Type*} [CommRing R]
  {X Y : ℕ → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
  (d : ∀ i, X (i+1) →ₗ[R] X i) (b : ∀ i, Y (i+1) →ₗ[R] Y i)
  (f : ∀ i, X i →ₗ[R] Y i) (hf : ∀ i x, b i (f (i+1) x) = f i (d i x))

theorem onH_bijective (h : ∀ i, Function.Bijective (f i)) (n : ℕ) :
    Function.Bijective (onH d b f hf n) := by
  constructor
  · apply onH_inj
    rintro x _ ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (h _).2 y
    exact ⟨z,(h _).1 ((hf _ z).symm.trans hy)⟩
  · apply onH_onto
    intro y hy
    obtain ⟨x,rfl⟩ := (h _).2 y
    exact ⟨x,(h _).1 ((hf _ x).symm.trans (hy.trans (map_zero _).symm)),
      by rw [sub_self]; exact Submodule.zero_mem _⟩

end Complex

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule envModule wordModule
variable (k : Type u) {D A : Type v} [Field k] [CommRing D] [Algebra k D]
  [Ring A] [Algebra k A] [Algebra D A] [IsScalarTower k D A]
local notation "T" => A ⊗[k] Aᵐᵒᵖ
local notation "C" => D ⊗[k] D
local notation "P" => RelWord k D D
local notation "Q" => RelWord k D A
local notation "π" => Bar.pair (A ⊗[k] Aᵐᵒᵖ) k
attribute [local instance low] coefficientModule coefficientComm
attribute [local instance high] pairModule
variable (R : Type v) [CommRing R] [Algebra R A] [SMulCommClass k R A] [SMulCommClass D R A]

variable (D A) in
/-- Tensor the D-bar resolution directly with the coefficient A over C = D ⊗ D. -/
def tensorBarD (n : ℕ) : A ⊗[C] (P (n+1)) →ₗ[R] A ⊗[C] (P n) where
  toFun := (centralD k D D n).lTensor A
  map_add' := map_add _
  map_smul' r z := by
    change (centralD k D D n).lTensor A (r • z) = r • (centralD k D D n).lTensor A z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul u x => rw [TensorProduct.smul_tmul',lTensor_tmul,lTensor_tmul,TensorProduct.smul_tmul']

variable (D A) in
abbrev centralTor (n : ℕ) :=
  Complex.H (X:=fun i => A ⊗[C] (P i)) (tensorBarD k D A R) n

variable (D A) in
def changeTerm (n : ℕ) : A ⊗[C] (P n) →ₗ[R] Tens k T A (Q n) where
  toFun := changeTensor k D A n
  map_add' := map_add _
  map_smul' r z := by
    change changeTensor k D A n (r • z) = r • changeTensor k D A n z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul u x => rw [TensorProduct.smul_tmul',changeTensor_tmul,changeTensor_tmul,pair_smul]

theorem changeTerm_chain (n : ℕ) (z : A ⊗[C] (P (n+1))) :
    tensR k R A (relD k D A n) (changeTerm k D A R (n+1) z) =
    changeTerm k D A R n (tensorBarD k D A R n z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul u x =>
    change tens k A _ (changeTensor k D A (n+1) (u ⊗ₜ[C] x)) =
      changeTensor k D A n ((centralD k D D n).lTensor A (u ⊗ₜ[C] x))
    rw [changeTensor_tmul,tens_pair,lTensor_tmul,changeTensor_tmul]
    exact congrArg (Bar.pair T k u) (ends_d k (Algebra.linearMap D A) (Algebra.linearMap D A) n x)

variable (D A) in
def changeTor (n : ℕ) : centralTor k D A R n →ₗ[R] homolog k R A (relD k D A) n :=
  Complex.onH (X:=fun i => A ⊗[C] (P i)) (Y:=fun i => Tens k T A (Q i))
    (tensorBarD k D A R) (fun n => tensR k R A (relD k D A n))
    (changeTerm k D A R) (changeTerm_chain k R) n

variable (D A) in
theorem changeTor_bijective (n : ℕ) : Function.Bijective (changeTor k D A R n) :=
  Complex.onH_bijective (X:=fun i => A ⊗[C] (P i)) (Y:=fun i => Tens k T A (Q i))
    (tensorBarD k D A R) (fun n => tensR k R A (relD k D A n))
    (changeTerm k D A R) (changeTerm_chain k R) (change_bijective k D A) n

end Divisibility.InvariantHomology.Outside
