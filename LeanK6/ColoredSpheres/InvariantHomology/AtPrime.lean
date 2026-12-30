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
The localized comparison is the Tor map induced by split multiplication.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.InsertionSquare
public import LeanK6.ColoredSpheres.InvariantHomology.FlatResolution

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

variable {D : Type v} [CommRing D] [Algebra k D] [Algebra R D] [Algebra D A]
  [IsScalarTower k R D] [IsScalarTower k D A] [IsScalarTower R D A]
  [IsLocalization S D]
  {ι : Type*} [Fintype ι] (e : Basis ι D A)
local notation "d" => relD k R B
local notation "b" => differential k B
local notation "d'" => relD k D A
local notation "b'" => differential k A

theorem abs_localized (n : ℕ) :
    IsLocalizedModule S (torMap k j b b' (wordMap k j) (word_chain k j) n) :=
  tor_localization k S j b b' (wordMap k j) (word_chain k j)
    (aug_onto k B) (abs_exact k S B) (exact_term k A) (word_aug k j S) n

include e in
theorem rel_localized (q : B ⊗[R] B →ₗ[R] A ⊗[D] A) [IsLocalizedModule S q]
    (hq : ∀ a c : B, q (a ⊗ₜ[R] c) = j a ⊗ₜ[D] j c) (n : ℕ) :
    IsLocalizedModule S (torMap k j d d' (relMap k j D q hq) (rel_chain k j D q hq) n) :=
  tor_localization k S j d d' (relMap k j D q hq) (rel_chain k j D q hq)
    (rel_onto k R B) (outer_relative_exact k S j e) (rel_exact_by_flat k e) (rel_aug k j D q hq S) n

omit [IsLocalization S D] [IsScalarTower R D A]
    [IsScalarTower k R D] [Algebra R D] in
include e in
theorem local_multiplication (σ : SplitMul D A) (n : ℕ) :
    Function.Surjective (Resolution.onTor d' b' (insertion k D A) (insertion_chain k D A) k R A n) :=
  Resolution.surjective d' b' (insertion k D A) (insertion_chain k D A)
    (rel_onto k D A) (rel_exact_by_flat k e) (exact_term k A) k R A (insertion_split k σ) n

include j e in
/-- Both vertical maps localize all tensor slots. On the source we identify
Tor over D ⊗ D with Tor over Aᵉ of the extended D-bar complex. The lower
horizontal map is induced by the split multiplication A ⊗[D] A → A. -/
theorem insertion_localized (σ : SplitMul D A) (n : ℕ) :
    Function.Surjective (LocalizedModule.map S (insertTor k R B R n)) := by
  obtain ⟨q,h,hq⟩ := localTensor (D:=D) S j.toLinearMap
  change ∀ a c : B, q (a ⊗ₜ[R] c) = j a ⊗ₜ[D] j c at hq
  let _ := abs_localized k S j n
  let _ := center_localization k j D q hq S n (rel_localized k S j e q hq n)
  exact square_onto S (insertTor k R B R n) (insertTor k D A R n)
    (centerTorMap k j D n) (torMap k j b b' (wordMap k j) (word_chain k j) n)
    (insertTor_natural k j D q hq n)
    (insertTor_onto k R n (local_multiplication k (R:=R) e σ n))

include j e in
theorem tor_surjective_via_bars (σ : SplitMul D A) (n : ℕ) :
    Function.Surjective (LocalizedModule.map S (centralMap k R B n)) :=
  onto_centralMap k S n (insertion_localized k S j e σ n)

end Divisibility.InvariantHomology.Outside
