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

public import LeanK6.ColoredSpheres.RelativeHomology.Trim
public import LeanK6.ColoredSpheres.RelativeHomology.Evaluation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Positive faces and products of invariant inputs under the four-slot projection. The
cyclic Haar identity gives the last edge.
-/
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
variable (μ : Integral k J) (f : Module.End k B) (hf : Equivariant τ τ f)
  (hi : ∀ x, f (f x) = f x) (hu : f 1 = 0)
local notation "P₄" => tensorAct τ 3 μ.e
local notation "P₅" => tensorAct τ 4 μ.e
local notation "F₄" => cut4 f
local notation "N₄" => normalize4 τ μ f
open Atlas Pentagon
open scoped unitInterval
variable {L : Type*} [Field L] [Algebra k L] {Ω : Type*}
  (D : Form I (Payload k B 3 →ₗ[k] L) Ω) (S : Set B)
  (hp : ∀ a ∈ S, f a = a) (hmul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)

theorem normalize4_pos {e a b c : B} (he : f e = e) (ha : f a = a)
    (hb : f b = b) (hc : f c = c) :
    N₄ (word4 e a b c) = P₄ (word4 e a b c) := by
  change P₄ (F₄ (word4 e a b c)) = _
  rw [cut4_word,he,ha,hb,hc]

include hf in
theorem normalize4_pos_avg {e a b c : B} (he : f e = e) (ha : f a = a)
    (hb : f b = b) (hc : f c = c) :
    N₄ (P₄ (word4 e a b c)) = P₄ (word4 e a b c) := by
  rw [normalize4_haar τ μ f hf,normalize4_pos τ μ f he ha hb hc]

include hf in
theorem invariant_image {x : B} (hx : x ∈ invSpace τ) : f x ∈ invSpace τ := by
  intro g
  rw [← hf,hx g,map_smul]

include hf in
theorem normalize4_inv {e a b c : B} (he : e ∈ invSpace τ) (ha : a ∈ invSpace τ)
    (hb : b ∈ invSpace τ) (hc : c ∈ invSpace τ) :
    N₄ (word4 e a b c) = word4 (f e) (f a) (f b) (f c) := by
  change P₄ (F₄ (word4 e a b c)) = _
  rw [cut4_word]
  have h : word4 (f e) (f a) (f b) (f c) ∈ invSpace (tensorAct τ 3) :=
    tensor_inv τ _ (invariant_image τ f hf he)
      (tensor_inv τ _ (invariant_image τ f hf ha)
        (tensor_inv τ τ (invariant_image τ f hf hb) (invariant_image τ f hf hc)))
  rw [h μ.e,μ.eps,one_smul]

variable [FiniteDimensional k J] [CharZero k] (hs : Function.Involutive (antipode k (A:=J)))
  (hm : MultActionCompat τ)

include hf hp hmul hs hm in
theorem normalize4_sides {e a b c d : B} (he : e ∈ S) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (h : Sides D (P₅ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))) :
    Sides (project D N₄) (P₅ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))) := by
  apply project_sides D N₄ _ h
  · erw [face_equiv τ hm 3 0 μ.e,slot₄_0]
    exact normalize4_pos_avg τ μ f hf (hp _ (hmul e he a ha)) (hp _ hb) (hp _ hc) (hp _ hd)
  · erw [face_equiv τ hm 3 1 μ.e,slot₄_1]
    exact normalize4_pos_avg τ μ f hf (hp _ he) (hp _ (hmul a ha b hb)) (hp _ hc) (hp _ hd)
  · erw [face_equiv τ hm 3 2 μ.e,slot₄_2]
    exact normalize4_pos_avg τ μ f hf (hp _ he) (hp _ ha) (hp _ (hmul b hb c hc)) (hp _ hd)
  · erw [face_equiv τ hm 3 3 μ.e,slot₄_3]
    exact normalize4_pos_avg τ μ f hf (hp _ he) (hp _ ha) (hp _ hb) (hp _ (hmul c hc d hd))
  · erw [last_average τ μ hs hm 3,wrap₄]
    exact normalize4_pos_avg τ μ f hf (hp _ (hmul d hd e he)) (hp _ ha) (hp _ hb) (hp _ hc)

end LeanK6.PeriodMaps.Unpack

