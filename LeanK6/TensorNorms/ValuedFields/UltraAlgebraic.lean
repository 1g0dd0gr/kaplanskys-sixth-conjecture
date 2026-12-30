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

public import LeanK6.TensorNorms.ValuedFields.UltraSequences
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

/-!
# Algebraic closedness of the bounded-sequence field

Cauchy's estimate is applied before passage to the quotient, simultaneously to all
coefficients in a lifted monic polynomial.
-/

noncomputable section
namespace LeanK6.Ultra

open Polynomial Filter
open scoped NNReal

variable {K : Type*} [NormedField K]

/-- A finite tuple of sequences has a common norm bound on a member of U. -/
theorem finite_bound {ι : Type*} (s : Finset ι) (f : ι → bounded K) :
    ∃ r : ℝ≥0, ∀ᶠ j in U, ∀ i ∈ s, ‖(f i).val j‖₊ ≤ r := by
  choose b hb using fun i => eventually_bounded (f i)
  refine ⟨s.sup b, s.eventually_all.mpr (fun i hi => ?_)⟩
  exact (hb i).mono fun j hj => hj.trans (Finset.le_sup hi)

/-- Monicity prevents escape to infinity. A uniform bound over the finite
list of lower coefficients controls every termwise root via Cauchy's bound. -/
theorem bounded_roots (q : (bounded K)[X]) (hq : q.Monic) (z : ℕ → K)
    (hz : ∀ j, (q.map (atIndex j)).IsRoot (z j)) : z ∈ bounded K := by
  obtain ⟨r, hr⟩ := finite_bound (Finset.range q.natDegree) q.coeff
  refine ⟨r + 1, ?_⟩
  filter_upwards [hr] with j hj
  have hm := hq.map (atIndex j)
  apply (IsRoot.norm_lt_cauchyBound hm.ne_zero (hz j)).le.trans
  rw [Polynomial.cauchyBound, hm.leadingCoeff, nnNorm_one, div_one, hq.natDegree_map]
  apply add_le_add_left
  apply Finset.sup_le
  intro i hi
  rw [coeff_map]
  exact hj i hi

variable [IsAlgClosed K]

/-- A monic polynomial of positive degree over the ring of bounded sequences has a root in
that ring before reduction. -/
theorem bounded_monic_root (q : (bounded K)[X]) (hq : q.Monic) (hd : q.degree ≠ 0) :
    ∃ x : bounded K, q.eval x = 0 := by
  have he (i : ℕ) : ∃ x : K, (q.map (atIndex i)).IsRoot x :=
    IsAlgClosed.exists_root _ (by rwa [hq.degree_map])
  choose z hz using he
  let x : bounded K := ⟨z, bounded_roots q hq z hz⟩
  refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
  change atIndex i (q.eval x) = 0
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
  exact hz i

variable (K) [IsUltrametricDist K]

/-- Algebraic closedness of the ultralimit field via a monic lift of the same degree. -/
instance extensionAlgClosed : IsAlgClosed (Extension K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hir
  have hl : p ∈ Polynomial.lifts (reduce K) :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr (fun n => reduce_surjective K (p.coeff n))
  obtain ⟨q, hq, hd, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  obtain ⟨x, hx⟩ := bounded_monic_root q hm (hd.trans_ne (degree_pos_of_irreducible hir).ne')
  refine ⟨reduce K x, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]

end LeanK6.Ultra
