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

public import LeanK6.ColoredSpheres.RelativeHomology.Block
public import LeanK6.ColoredSpheres.RelativeHomology.Germs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Haar normalization after splitting off the unit in each of four
slots. The two projections commute, and the cyclic order is preserved. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)

def cut4 (f : Module.End k B) : Module.End k (Payload k B 3) := cast4 f f f f

def normalize4 (μ : Integral k J) (f : Module.End k B) : Module.End k (Payload k B 3) :=
  (tensorAct τ 3 μ.e).comp (cut4 f)

variable (μ : Integral k J) (f : Module.End k B) (hf : Equivariant τ τ f)
  (hi : ∀ x, f (f x) = f x) (hu : f 1 = 0)
local notation "P₄" => tensorAct τ 3 μ.e
local notation "P₅" => tensorAct τ 4 μ.e
local notation "F₄" => cut4 f
local notation "N₄" => normalize4 τ μ f

theorem cut4_word (e a b c : B) :
    F₄ (word4 e a b c) = word4 (f e) (f a) (f b) (f c) :=
  cast4_pure f f f f e a b c

include hf in
theorem cut4_commute : Equivariant (tensorAct τ 3) (tensorAct τ 3) F₄ :=
  cast4_equiv τ τ τ τ τ f f f f hf hf hf hf

include hi in
theorem cut4_idem (x : Payload k B 3) : F₄ (F₄ x) = F₄ x := by
  have eq : (cut4 f).comp F₄ = F₄ := by
    apply ext₃
    intro e a b c
    change F₄ (F₄ (word4 e a b c)) = F₄ (word4 e a b c)
    rw [cut4_word,cut4_word,hi,hi,hi,hi]
  exact LinearMap.congr_fun eq x

theorem cut4_cyclic (x : Payload k B 3) :
    F₄ (peel k B 2 x) = peel k B 2 (F₄ x) := by
  have eq : (cut4 f).comp (peel k B 2).toLinearMap = (peel k B 2).toLinearMap.comp F₄ := by
    apply ext₃
    intro e a b c
    change F₄ (peel k B 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) = peel k B 2 (F₄ (word4 e a b c))
    rw [rot₃_apply]
    change F₄ (word4 c e a b) = peel k B 2 (F₄ (word4 e a b c))
    rw [cut4_word,cut4_word]
    exact (rot₃_apply (k:=k) (f e) (f a) (f b) (f c)).symm
  exact LinearMap.congr_fun eq x

include hf in
theorem normalize4_haar (x : Payload k B 3) : N₄ (P₄ x) = N₄ x := by
  change P₄ (F₄ (P₄ x)) = P₄ (F₄ x)
  rw [cut4_commute τ f hf]
  exact LinearMap.congr_fun (average_idem μ (tensorAct τ 3)) _

include hf hi in
theorem normalize4_mem (x : Payload k B 3) :
    N₄ x ∈ invSpace (tensorAct τ 3) ∧ F₄ (N₄ x) = N₄ x := by
  refine ⟨average_mem μ (tensorAct τ 3) (F₄ x),?_⟩
  change F₄ (P₄ (F₄ x)) = P₄ (F₄ x)
  rw [cut4_commute τ f hf,cut4_idem f hi]

theorem normalize4_fixed {x : Payload k B 3} (hx : x ∈ invSpace (tensorAct τ 3))
    (hf' : F₄ x = x) : N₄ x = x := by
  change P₄ (F₄ x) = x
  rw [hf',hx μ.e,μ.eps,one_smul]

include hu in
theorem normalize4_unit (e a b c : B) (h : e = 1 ∨ a = 1 ∨ b = 1 ∨ c = 1) :
    N₄ (word4 e a b c) = 0 := by
  change P₄ (F₄ (word4 e a b c)) = 0
  rw [cut4_word]
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [word4,hu,TensorProduct.zero_tmul,TensorProduct.tmul_zero,map_zero]

variable [FiniteDimensional k J] [CharZero k] (hs : Function.Involutive (antipode k (A:=J)))

include hs in
theorem normalize4_cyclic (x : Payload k B 3) :
    N₄ (peel k B 2 x) = peel k B 2 (N₄ x) := by
  change P₄ (F₄ (peel k B 2 x)) = peel k B 2 (P₄ (F₄ x))
  rw [cut4_cyclic]
  exact (peel_average τ μ hs 2 (F₄ x)).symm

end LeanK6.PeriodMaps.Unpack

