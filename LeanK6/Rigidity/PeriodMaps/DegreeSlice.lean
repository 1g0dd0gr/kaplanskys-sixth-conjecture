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

public import LeanK6.ColoredSpheres.RelativeHomology.FiveFactorTotal
public import LeanK6.ColoredSpheres.RelativeHomology.WeightStable
public import LeanK6.Rigidity.PeriodMaps.DegreeProjectors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The calculation uses positive Haar-fixed four- and five-slot tensors in a single total
degree. The trivial-label condition concerns restrictions of harmonic forms along
inclusions of the trivial system.
-/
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
open Atlas
variable {Ω : Type*} {X G : Type*} [Group G] [AddCommGroup X] [Module k X]
  (u : Period k G (Dual k X))
  (ω : Form unitInterval (Payload k (DiskAlg C T) 3 →ₗ[k] k) Ω) (r : ℕ)

def onFour (x : Payload k B 3) : Prop :=
  x ∈ invSpace (tensorAct τ₀ 3) ∧ F₊ x = x ∧ x ∈ part C T α

def onTrivial (x : Payload k B 3) : Prop :=
  x ∈ unitLabels C T ∧ F₊ x = x ∧ x ∈ part C T α

def onFive (y : Payload k B 4) : Prop :=
  y ∈ invSpace (tensorAct τ₀ 4) ∧ trim5 C T y = y ∧ y ∈ fiber D₅ α

def DegreeSlice : Prop := Restricted τ₀ u ω r T (onFour C T α) (onTrivial C T α) (onFive C T α)

theorem projectors : Projectors τ₀ μ f₊ (positives C T) q₄ q₅
    (onFour C T α) (onTrivial C T α) (onFive C T α) where
  fixed := by
    intro x hx hpos
    have h := total_clean C T α hx hpos
    exact ⟨h,h.1⟩
  cyclic := total_cyclic C T α
  tok := by
    intro e a b c he ha hb hc he' ha' hb' hc'
    have hf : F₊ (q₄ (word4 (k:=k) e a b c)) = q₄ (word4 (k:=k) e a b c) := by
      rw [trim_total,cut4_word,he',ha',hb',hc']
    exact ⟨take_unitLabels C T α he ha hb hc,hf,take_mem _ _ _⟩
  five := by
    intro e a b c d he ha hb hc hd
    exact total5_clean C T α μ (trim5_positive C T he ha hb hc hd)
  edge := total_face C T α
  last := total_wrap C T α

variable (hs : Function.Involutive (antipode k (A:=J))) (ht : diskAct C T T.curl = 1)
include hs ht in
theorem DegreeSlice.positive [NeZero r] (h : DegreeSlice C T α u ω r) :
    PositiveCharts τ₀ μ f₊ (Unpack.project (k:=k) («B»:=DiskAlg C T) (L:=k) ω q₄) (positives C T) T :=
  Projectors.positive τ₀ μ f₊ u ω (positives C T) r T q₄ q₅
    (onFour C T α) (onTrivial C T α) (onFive C T α) hs ht (projectors C T α μ) h

end LeanK6.PeriodMaps.Selection

