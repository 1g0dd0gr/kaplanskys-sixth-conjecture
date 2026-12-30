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

public import LeanK6.ColoredSpheres.RelativeHomology.FourFactorTotal
public import LeanK6.ColoredSpheres.RelativeHomology.ScaleFaces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! In five slots the Haar-fixed positive part is preserved by every
weight projector, and all five side restrictions commute exactly with
the projector of the four-slot coefficient space. -/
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
local notation "D₅" => words C T 4
local notation "q₅" => take (words C T 4) α
open LeanK6.TraceBounds.AntipodeTrace
variable (μ : Integral k J)

def trim5 : Module.End k (Payload k B 4) :=
  TensorProduct.map f₊ F₊

theorem trim5_scale (t : I → k) (x : Payload k B 4) :
    trim5 C T (D₅ t x) = D₅ t (trim5 C T x) := by
  change B ⊗[k] Payload k B 3 at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change TensorProduct.map f₊ F₊ (TensorProduct.map (letters C T t) (D₄ t) (x ⊗ₜ[k] y)) =
      TensorProduct.map (letters C T t) (D₄ t) (TensorProduct.map f₊ F₊ (x ⊗ₜ[k] y))
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      TensorProduct.map_tmul,letters_trim,trim_scale]

theorem trim5_equiv : Equivariant (tensorAct τ₀ 4) (tensorAct τ₀ 4) (trim5 C T) :=
  pair_map τ₀ τ₀ (tensorAct τ₀ 3) (tensorAct τ₀ 3) f₊ F₊ (nonemptyPart_equiv C T)
    (cut4_commute τ₀ _ (nonemptyPart_equiv C T))

theorem trim5_positive {e a b c d : B} (he : e ∈ positives C T)
    (ha : a ∈ positives C T) (hb : b ∈ positives C T)
    (hc : c ∈ positives C T) (hd : d ∈ positives C T) :
    trim5 C T (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) =
      e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) := by
  change TensorProduct.map f₊ F₊ (e ⊗ₜ[k] (word4 a b c d)) = _
  rw [TensorProduct.map_tmul,cut4_word,nonemptyPart_positive _ _ he,nonemptyPart_positive _ _ ha,
    nonemptyPart_positive _ _ hb,nonemptyPart_positive _ _ hc,nonemptyPart_positive _ _ hd]
  rfl

theorem total5_equiv : Equivariant (tensorAct τ₀ 4) (tensorAct τ₀ 4) q₅ := by
  intro g x
  symm
  exact Spanned.natural D₅ α (spanned_words C T 4) D₅ (tensorAct τ₀ 4 g)
    (fun t y => (applyAll_equiv τ₀ _ (scale_equiv C T t) 4 g y).symm) x

theorem trim5_total (x : Payload k B 4) : trim5 C T (q₅ x) = q₅ (trim5 C T x) :=
  Spanned.natural D₅ α (spanned_words C T 4) D₅ (trim5 C T) (trim5_scale C T) x

theorem total5_clean {x : Payload k B 4} (h : trim5 C T x = x) :
    let z := q₅ (tensorAct τ₀ 4 μ.e x)
    z ∈ invSpace (tensorAct τ₀ 4) ∧ trim5 C T z = z ∧ z ∈ fiber D₅ α := by
  dsimp only
  refine ⟨?_,?_,take_mem _ _ _⟩
  · rw [total5_equiv C T α μ.e]
    exact average_mem _ _ _
  · rw [trim5_total,trim5_equiv C T μ.e,h]

theorem total_face (i : ℕ) (w : Payload k B 4) :
    face k B 3 i (q₅ w) = q₄ (face k B 3 i w) :=
  Spanned.natural D₅ α (spanned_words C T 4) D₄ (face k B 3 i)
    (fun t x => scale_face (scale C T t) 3 i x) w

theorem total_wrap (w : Payload k B 4) :
    lastFace k B 3 (q₅ w) = q₄ (lastFace k B 3 w) :=
  Spanned.natural D₅ α (spanned_words C T 4) D₄ (lastFace k B 3)
    (fun t x => scale_wrap4 (scale C T t) x) w

end LeanK6.PeriodMaps.Selection

