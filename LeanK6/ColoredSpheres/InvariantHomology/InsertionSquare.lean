/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/- Localization of the insertion map on Tor in the central chain model. -/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Insertion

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
attribute [local instance low] coeffCommutes tensModule envModule wordModule coefficientModule coefficientComm
attribute [local instance high] pairModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (j : B →ₐ[R] A)
  (D : Type v) [CommRing D] [Algebra k D] [Algebra R D] [Algebra D A]
  [IsScalarTower k R D] [IsScalarTower k D A] [IsScalarTower R D A]
local notation "C" => R ⊗[k] R
local notation "C'" => D ⊗[k] D
local notation "P" => RelWord k R R
local notation "P'" => RelWord k D D
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "T'" => A ⊗[k] Aᵐᵒᵖ
local notation "Q" => RelWord k R B
local notation "Q'" => RelWord k D A
local notation "η" => Algebra.ofId R D
variable (q : B ⊗[R] B →ₗ[R] A ⊗[D] A)
  (hq : ∀ a c : B, q (a ⊗ₜ[R] c) = j a ⊗ₜ[D] j c)
local notation "F" => relMap k η D (centerAug R D) (centerAug_tmul R D)
local notation "G" => relMap k j D q hq
local notation "d" => relD k R B
local notation "d'" => relD k D A

local notation "b" => differential k B
local notation "b'" => differential k A

include hq in
theorem insertTor_natural (n : ℕ) (x : centralTor k R B R n) :
    torMap k j b b' (wordMap k j) (word_chain k j) n (insertTor k R B R n x) =
    insertTor k D A R n (centerTorMap k j D n x) := by
  rw [insertTor_factor,insertTor_factor,comp_apply,comp_apply]
  refine Eq.trans (tor_square k j d d' G (rel_chain k j D q hq)
    b b' (wordMap k j) (word_chain k j) (insertion k R B) (insertion_chain k R B)
    (insertion k D A) (insertion_chain k D A) (bar_square k j D q hq) n _) ?_
  exact congrArg _ (LinearMap.congr_fun (changeTor_natural k j D q hq n) x)

variable (R B) in
theorem insertTor_eq (n : ℕ) :
    insertTor k R B R n = (centralMap k R B n).comp (changeTor k R B R n) := by
  rw [insertTor_factor]
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply]
  generalize changeTor k R B R n x = y
  induction y using Submodule.Quotient.induction_on with
  | H x => rfl

theorem onto_centralMap (S : Submonoid R) (n : ℕ)
    (h : Function.Surjective (LocalizedModule.map S (insertTor k R B R n))) :
    Function.Surjective (LocalizedModule.map S (centralMap k R B n)) := by
  rw [insertTor_eq] at h
  intro y
  obtain ⟨x,rfl⟩ := h y
  induction x using LocalizedModule.induction_on with
  | h x s =>
    exact ⟨LocalizedModule.mk (changeTor k R B R n x) s,by
      rw [LocalizedModule.map_mk,LocalizedModule.map_mk,comp_apply]⟩

end Divisibility.InvariantHomology.Outside
