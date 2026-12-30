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

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Comparison of coefficient fields for the arithmetic condition

The field isomorphism is algebraic. Each field retains its own topology, absolute
value and lattice.
-/
noncomputable section
namespace LeanK6.PeriodMaps
open Cardinal
open scoped Cardinal

variable (p : ℕ) [Fact p.Prime]

theorem padic_card : #(ℚ_[p]) = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p])
  calc
    #(ℚ_[p]) ≤ #(CauSeq ℚ (padicNorm p)) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by rw [mk_arrow,mk_eq_aleph0 ℚ,mk_nat,lift_id,aleph0_power_aleph0]

theorem padic_closure_card : #(PadicAlgCl p) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)
    rwa [padic_card, max_eq_left aleph0_lt_continuum.le] at h
  · rw [← padic_card p]
    exact mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective

/-- An isomorphism of abstract fields. -/
def padicIso : PadicAlgCl p ≃+* ℂ := Classical.choice <|
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [padic_closure_card]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp ((padic_closure_card p).trans Cardinal.mk_complex.symm))

def padicEmbedding : PadicAlgCl p →+* ℂ := (padicIso p).toRingHom

end LeanK6.PeriodMaps
