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

public import LeanK6.Rigidity.PeriodMaps.DegreeSlice
public import LeanK6.Rigidity.PeriodMaps.IntervalProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5400

/-! §4.4. Normalize an unrestricted form by the total content, positive
word and Haar projections. The result is homogeneous on every interval
and still reads the prescribed four-point blocks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Selection
open Module LinearMap
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open Atlas Pentagon Unpack FourFaces Canonical
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] (C : ι → Label k J) (T : Crossing k J)
  (α : ι → ℕ) (μ : Integral k J)
local notation "B" => DiskAlg C T
local notation "τ" => diskAct C T
local notation "f₊" => nonemptyPart C T
local notation "F₊" => cut4 f₊
local notation "N₄" => normalize4 τ μ f₊
local notation "D₄" => words C T 3
local notation "q₄" => take (words C T 3) α

theorem commute_words (t t' : ι → k) (z : Payload k B 3) :
    D₄ t (D₄ t' z) = D₄ t' (D₄ t z) := by
  have eq : (D₄ t).comp (D₄ t') = (D₄ t').comp (D₄ t) := by
    apply ext₃
    intro e a b c
    rw [words_cut4, words_cut4]
    change cut4 (letters C T t) (cut4 (letters C T t') (word4 e a b c)) =
      cut4 (letters C T t') (cut4 (letters C T t) (word4 e a b c))
    have hl : ∀ x, letters C T t (letters C T t' x) = letters C T t' (letters C T t x) :=
      scales_commute C T t t'
    rw [cut4_word, cut4_word, cut4_word, cut4_word, hl, hl, hl, hl]
  exact LinearMap.congr_fun eq z

theorem take_scaled (t : ι → k) (z : Payload k B 3) :
    q₄ (D₄ t z) = RibbonOperators.weight t α • q₄ z :=
  (Spanned.natural D₄ α (spanned_words C T 3) D₄ (D₄ t) (commute_words C T t) z).symm.trans
    (take_mem D₄ α z t)

theorem take_normalize (z : Payload k B 3) :
    q₄ (N₄ z) = N₄ (q₄ z) := by
  change q₄ (tensorAct τ 3 μ.e (F₊ z)) = tensorAct τ 3 μ.e (F₊ (q₄ z))
  rw [total_equiv, trim_total]

variable {Ω : Type} (D : Form I (Dual k (Payload k (DiskAlg C T) 3)) Ω)

def normalized : Form I (Dual k (Payload k B 3)) Ω :=
  project (project D q₄) N₄

theorem normalized_homogeneous (t : ι → k) (z : Payload k B 3) :
    Form.Compare (normalized C T α μ D) (normalized C T α μ D)
      (probe (D₄ t z)) (probe (RibbonOperators.weight t α • z)) standard standard := by
  apply project_equal D q₄ (x := N₄ (D₄ t z)) (y := N₄ (RibbonOperators.weight t α • z))
  rw [take_normalize, take_normalize, take_scaled]
  simp only [map_smul]

variable {X G : Type} [AddCommGroup X] [Module k X] [Group G]
  {r : ℕ} {q : Period k G (Dual k X)}

def normalized_slice (s : IntervalSlice τ T D r q) (h : ∀ x, onFour C T α (s.a x)) :
    IntervalSlice τ T (normalized C T α μ D) r q where
  ρ := s.ρ
  dual := s.dual
  f := s.f
  onto := s.onto
  mark := s.mark
  a := s.a
  fixed := s.fixed
  turns := s.turns
  charts := s.charts
  F := s.F
  iso := s.iso
  trace := by
    intro x
    change Form.Compare D s.F (probe (q₄ (N₄ (s.a x)))) (evaluate x) standard standard
    rw [normalize4_fixed τ μ f₊ (s.fixed x) (h x).2.1, take_eq D₄ α _ (h x).2.2]
    exact s.trace x

variable [Module.Finite k J] [NeZero r] {H : Type*} [Group H]
  (u : Period k H (Dual k X))
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) (ht : diskAct C T T.curl = 1)

include hs ht in
theorem normalized_germs (d : DegreeSlice C T α u D r) :
    Germs τ (normalized C T α μ D) μ (positives C T) :=
  PositiveCharts.extend τ μ f₊ (nonemptyPart_equiv C T) (nonemptyPart_idem C T)
    (nonemptyPart_one C T) (project D q₄) (positives C T)
    (fun _ h => nonemptyPart_positive C T h)
    (fun _ h _ h' => positives_mul C T h h') T hs (disk_compat C T) ht
    (positives_full C T) (DegreeSlice.positive C T α μ u D r hs ht d)

end LeanK6.PeriodMaps.Selection
