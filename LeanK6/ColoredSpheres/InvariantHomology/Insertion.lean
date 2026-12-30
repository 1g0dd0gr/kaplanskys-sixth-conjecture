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
Central insertion from the ordinary central bar complex. Its factorization is change of rings followed by split multiplication.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.CenterSquare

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

local notation "d" => relD k D A
local notation "b" => differential k A
local notation "I" => insertion k D A
local notation "hI" => insertion_chain k D A

variable (D A) in
def insertTerm (n : ℕ) : A ⊗[C] (P n) →ₗ[R] Tens k T A (Word k A n) :=
  (tensR k R A (I n)).comp (changeTerm k D A R n)

theorem insertTerm_tmul (n : ℕ) (u : A) (x : P n) :
    insertTerm k D A R n (u ⊗ₜ[C] x) = π u (I n (place k D A n x)) := by
  change tens k A _ (changeTensor k D A n (u ⊗ₜ[C] x)) = _
  rw [changeTensor_tmul,tens_pair]

theorem insertTerm_chain (n : ℕ) (z : A ⊗[C] (P (n+1))) :
    tensR k R A (b n) (insertTerm k D A R (n+1) z) =
    insertTerm k D A R n (tensorBarD k D A R n z) := by
  rw [insertTerm,comp_apply,Resolution.tensor_chain d b I hI,changeTerm_chain]
  rfl

variable (D A) in
/-- The map from Tor over D ⊗ D to Tor over the enveloping algebra of A. -/
def insertTor (n : ℕ) : centralTor k D A R n →ₗ[R] homolog k R A b n :=
  Complex.onH (X:=fun i => A ⊗[C] (P i)) (Y:=fun i => Tens k T A (Word k A i))
    (tensorBarD k D A R) (fun n => tensR k R A (b n))
    (insertTerm k D A R) (insertTerm_chain k R) n

variable (D A) in
theorem insertTor_factor (n : ℕ) :
    insertTor k D A R n =
      (Resolution.onTor d b I hI k R A n).comp (changeTor k D A R n) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

theorem insertTor_onto (n : ℕ)
    (h : Function.Surjective (Resolution.onTor d b I hI k R A n)) :
    Function.Surjective (insertTor k D A R n) := by
  rw [insertTor_factor]
  exact h.comp (changeTor_bijective k D A R n).2

end Divisibility.InvariantHomology.Outside
