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
public import LeanK6.ColoredSpheres.RelativeHomology.Trim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The projector to one fixed simultaneous content in four slots
commutes with Haar averaging, cyclic rotation, and removal of all
empty slots. -/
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

theorem words_cut4 (t : I → k) : D₄ t = cut4 (letters C T t) := rfl

theorem total_equiv : Equivariant (tensorAct τ₀ 3) (tensorAct τ₀ 3) q₄ := by
  intro g x
  symm
  exact Spanned.natural D₄ α (spanned_words C T 3) D₄ (tensorAct τ₀ 3 g)
    (fun t y => (cut4_commute τ₀ _ (scale_equiv C T t) g y).symm) x

theorem total_cyclic (x : Payload k B 3) :
    q₄ (peel k B 2 x) = peel k B 2 (q₄ x) := by
  symm
  exact Spanned.natural D₄ α (spanned_words C T 3) D₄ (peel k B 2).toLinearMap
    (fun t y => (cut4_cyclic (letters C T t) y).symm) x

theorem scales_commute (t u : I → k) (x : B) :
    scale C T t (scale C T u x) = scale C T u (scale C T t x) := by
  induction x using disk_ind C T with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | of p y =>
    rw [scale_single,scale_single,map_smul,map_smul,scale_single,scale_single,smul_comm]

theorem letters_trim (t : I → k) (x : B) :
    f₊ (letters C T t x) = letters C T t (f₊ x) := by
  change scale C T t x - scale C T (fun _ => 0) (scale C T t x) =
    scale C T t (x - scale C T (fun _ => 0) x)
  rw [map_sub,scales_commute]

theorem trim_scale (t : I → k) (x : Payload k B 3) :
    F₊ (D₄ t x) = D₄ t (F₊ x) := by
  have eq : (cut4 f₊).comp (D₄ t) = (D₄ t).comp F₊ := by
    apply ext₃
    intro e a b c
    rw [words_cut4]
    change F₊ (cut4 (letters C T t) (word4 e a b c)) =
      cut4 (letters C T t) (F₊ (word4 e a b c))
    rw [cut4_word,cut4_word,cut4_word,cut4_word,
      letters_trim,letters_trim,letters_trim,letters_trim]
  exact LinearMap.congr_fun eq x

theorem trim_total (x : Payload k B 3) : F₊ (q₄ x) = q₄ (F₊ x) :=
  Spanned.natural D₄ α (spanned_words C T 3) D₄ F₊ (trim_scale C T) x

theorem total_clean {x : Payload k B 3} (h : x ∈ invSpace (tensorAct τ₀ 3)) (hpos : F₊ x = x) :
    q₄ x ∈ invSpace (tensorAct τ₀ 3) ∧ F₊ (q₄ x) = q₄ x ∧ q₄ x ∈ part C T α := by
  refine ⟨?_,by rw [trim_total,hpos],take_mem _ _ _⟩
  intro g
  rw [← total_equiv C T α g x,h g,map_smul]

end LeanK6.PeriodMaps.Selection

