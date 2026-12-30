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

public import LeanK6.Rigidity.Cohomology.Complex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Smart truncation below the codimension of a stratum in the unshifted
Deligne construction. The embedding of the initial segment implements
the usual τ≤c−1 in nonnegative cohomological degrees.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

set_option maxHeartbeats 400000

def finiteShape (c : ℕ) : ComplexShape (Fin c) where
  Rel i j := i.val + 1 = j.val
  next_eq h h' := Fin.ext (h.symm.trans h')
  prev_eq h h' := Fin.ext (Nat.succ.inj (h.trans h'.symm))

def below (c : ℕ) : ComplexShape.Embedding (finiteShape c) (ComplexShape.up ℕ) where
  f := Fin.val
  injective_f := Fin.val_injective
  rel h := h

instance (c : ℕ) : (below c).IsTruncLE where
  rel' _ _ h := h
  mem_prev := by
    intro i j h
    change i+1 = j.val at h
    exact ⟨⟨i, by omega⟩, rfl⟩

variable {C : Type*} [Category C] [Abelian C]

theorem single_quasiIso_truncated (A : C) (c : ℕ) (h : 0 < c) :
    QuasiIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ C).obj A) (below c)) := by
  rw [quasiIso_ιTruncLE_iff_isSupported]
  constructor
  intro n hₙ
  cases n with
  | zero => exact (hₙ ⟨0, h⟩ rfl).elim
  | succ n => apply CochainComplex.exactAt_succ_single_obj

variable (A : C) (B : ℕ → C) (d : ∀ n : ℕ, B n ⟶ B (n+1))
  (sq : ∀ n, d n ≫ d (n+1) = 0) (ι : A ⟶ B 0) (hι : ι ≫ d 0 = 0)

theorem augment_quasiIso_truncated (c : ℕ) (mono : Mono ι)
    (at_zero : (ShortComplex.mk ι (d 0) hι).Exact)
    (positive : ∀ n, n+1 < c → (ShortComplex.mk (d n) (d (n+1)) (sq n)).Exact) :
    QuasiIso (truncLEMap (augment A B d sq ι hι) (below c)) := by
  rw [quasiIso_truncLEMap_iff]
  intro i n e
  have hn : n < c := e ▸ i.isLt
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr ⟨at_zero, mono⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [augment]; exact (augment_zero A B d sq ι hι).symm)
        (by simp; exact (CochainComplex.of_d B d 0).symm)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1) (by simp) (by simp)]
      dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
      simp only [CochainComplex.of_d]
      exact positive n hn
    · apply CochainComplex.exactAt_succ_single_obj

end LeanK6.PeriodMaps.Sphere.Geo.Derived
