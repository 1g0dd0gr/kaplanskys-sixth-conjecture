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

public import LeanK6.ColoredSpheres.RelativeHomology.Spanned
public import LeanK6.ColoredSpheres.RelativeHomology.Augment
public import LeanK6.ColoredSpheres.RelativeHomology.Retain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Projectors preserve any subspace stable under all scales. In
particular the fixed-total-degree pieces of a product of four invariant
labels still lie in the space of trivial labels. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Selection
open Unpack InvariantIntegral
open LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators FourFaces
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
universe u v w
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J) (α : I → ℕ)
local notation "U" => fun t => Label.X (wordOf C t)
local notation "B" => DiskAlg C T
local notation "π₀" => single C T
local notation "τ₀" => diskAct C T
local notation "f₊" => nonemptyPart C T
local notation "F₊" => cut4 f₊
local notation "D₄" => words C T 3
local notation "q₄" => take (words C T 3) α

theorem Spanned.stable {K Y Z : Type*} [Field K] [CharZero K] [Fintype Y]
    [AddCommGroup Z] [Module K Z] (A : (Y → K) → Module.End K Z)
    (h : Spanned A) (β : Y → ℕ) (D : Submodule K Z)
    (hs : ∀ t, ∀ x ∈ D, A t x ∈ D) {x : Z} (hx : x ∈ D) :
    take A β x ∈ D := by
  let actQuot := fun t => D.mapQ D (A t) (show D ≤ Submodule.comap (A t) D from
    fun _ hv => hs t _ hv)
  have eq := Spanned.natural A β h actQuot D.mkQ (fun _ _ => rfl) x
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQ (take A β x) = 0
  rw [eq,(show D.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero D).mpr hx),map_zero]

def unitLabels : Submodule k (Payload k B 3) :=
  Submodule.span k {x | ∃ e a b c : B, e ∈ invSpace τ₀ ∧ a ∈ invSpace τ₀ ∧
    b ∈ invSpace τ₀ ∧ c ∈ invSpace τ₀ ∧ x = word4 e a b c}

theorem scale_unitLabels (t : I → k) (x : Payload k B 3) (hx : x ∈ unitLabels C T) :
    D₄ t x ∈ unitLabels C T := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  | smul c x _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
  | mem x hx =>
    obtain ⟨e,a,b,c,he,ha,hb,hc,rfl⟩ := hx
    change cut4 (scale C T t).toLinearMap (word4 e a b c) ∈ unitLabels C T
    rw [cut4_word]
    have h {x : B} (hx : x ∈ invSpace τ₀) : scale C T t x ∈ invSpace τ₀ :=
      invariant_image τ₀ _ (scale_equiv C T t) hx
    exact Submodule.subset_span ⟨_,_,_,_,h he,h ha,h hb,h hc,rfl⟩

theorem take_unitLabels {e a b c : B} (he : e ∈ invSpace τ₀) (ha : a ∈ invSpace τ₀)
    (hb : b ∈ invSpace τ₀) (hc : c ∈ invSpace τ₀) :
    q₄ (word4 e a b c) ∈ unitLabels C T :=
  Spanned.stable D₄ (spanned_words C T 3) α _ (scale_unitLabels C T)
    (Submodule.subset_span ⟨e,a,b,c,he,ha,hb,hc,rfl⟩)

end LeanK6.PeriodMaps.Selection

