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
The two bar models for central Tor agree on all tensor entries under localization.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.CentralNatural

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

omit [IsScalarTower R D A] in
theorem strip_segment (n : ℕ) (w : Fin n → R) (b : B) :
    stripMap k j D n (segment k n w b) = segment k n (η ∘ w) (j b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment,segment,strip_tmul,ih]; rfl

theorem relMap_row (n : ℕ) (w : Fin (n-1) → R) (a b : B) :
    G n (row k n w a b) = row k n (η ∘ w) (j a) (j b) := by
  change relMapRaw k j D q n (row k n w a b) = _
  cases n with
  | zero => exact hq _ _
  | succ n => rw [row,row,relMap_tmul,strip_segment]

theorem place_row (n : ℕ) (w : Fin (n-1) → R) (r s : R) :
    place k R B n (row k n w r s) = row k n w (algebraMap R B r) (algebraMap R B s) :=
  ends_row k (Algebra.linearMap R B) (Algebra.linearMap R B) n w r s

theorem place_natural (n : ℕ) (x : P n) :
    G n (place k R B n x) = place k D A n (F n x) := by
  induction x using row_induction k n with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure w r s =>
    rw [place_row,relMap_row,relMap_row,place_row,AlgHom.commutes,AlgHom.commutes]
    change _ = row k n (η ∘ w) (algebraMap D A (algebraMap R D r))
      (algebraMap D A (algebraMap R D s))
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

theorem changeTerm_natural (n : ℕ) (x : B ⊗[C] (P n)) :
    induce k j (G n) (changeTerm k R B R n x) =
    changeTerm k D A R n (centerTerm k j D n x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul u x =>
    change induce k j (G n) (changeTensor k R B n (u ⊗ₜ[C] x)) =
      changeTensor k D A n (centerTensor k j D n (u ⊗ₜ[C] x))
    rw [changeTensor_tmul,centerTensor_tmul,changeTensor_tmul,induce_pair,place_natural]

theorem changeTor_natural (n : ℕ) :
    (torMap k j d d' G (rel_chain k j D q hq) n).comp (changeTor k R B R n) =
    (changeTor k D A R n).comp (centerTorMap k j D n) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply congrArg (Submodule.Quotient.mk (p:=bdR k R A d' n))
    apply Subtype.ext
    exact changeTerm_natural k j D q hq _ x.val

theorem center_localization (S : Submonoid R) (n : ℕ)
    (h : IsLocalizedModule S (torMap k j d d' G (rel_chain k j D q hq) n)) :
    IsLocalizedModule S (centerTorMap k j D n) := by
  rw [← IsLocalizedModule.comp_iff_of_bijective_left _ _ (changeTor_bijective k D A R n),
    ← changeTor_natural k j D q hq,
    IsLocalizedModule.comp_iff_of_bijective_right _ _ (changeTor_bijective k R B R n)]
  exact h

end Divisibility.InvariantHomology.Outside
