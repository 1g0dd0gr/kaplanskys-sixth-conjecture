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

public import LeanK6.Algebra.Antipode.Compression

public section

/-!
# Eigenvectors from a multiplicity block (§7.2)

The coordinate inclusion carries a nonzero eigenvector of the block to PQ because the
operator commutes with the corresponding simple-factor projector.
-/

namespace LeanK6.TracePairing
open Matrix

variable {K : Type*} [Field K]

theorem eigenvector_of_compression {V M : Type*}
    [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    (e : M ↪ V) (T : Matrix V V K)
    (h : T * (incl e K * (incl e K)ᵀ) = (incl e K * (incl e K)ᵀ) * T)
    {v : M → K} {r : K} (hv : v ≠ 0)
    (he : ((incl e K)ᵀ * T * incl e K) *ᵥ v = r • v) :
    ∃ w : V → K, w ≠ 0 ∧ T *ᵥ w = r • w := by
  have hT : T * incl e K = incl e K * ((incl e K)ᵀ * T * incl e K) := by
    have hp := congrArg (fun X => X * incl e K) h
    simpa only [Matrix.mul_assoc, incl_leftInverse, Matrix.mul_one] using hp
  refine ⟨incl e K *ᵥ v, ?_, ?_⟩
  · intro hzero
    have z := congrArg (fun w => (incl e K)ᵀ *ᵥ w) hzero
    apply hv
    simpa only [Matrix.mulVec_mulVec, incl_leftInverse,
      Matrix.one_mulVec, Matrix.mulVec_zero] using z
  · rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {D M : I → Type*}
variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
variable {T : Raw D M K} {N w : K} {J : I}

theorem raw_eigenvector (hT : CommutesWithUnits T) (u : D J) (a : M J)
    (hw : w ≠ 0) (h : LocalTest N w (slice D T ⟨J,u⟩ ⟨J,u⟩)) :
    ∃ v : Carrier D M × Carrier D M → K, v ≠ 0 ∧ T *ᵥ v = (N / w) • v := by
  obtain ⟨v, hv, he⟩ := eigenvector hw h a
  rw [slice_eq_compression] at he
  exact eigenvector_of_compression (copyAt M u u) T (hT J J u u u u) hv he

theorem raw_power_entry (hT : CommutesWithUnits T) (u : D J) (a : M J)
    (hw : w ≠ 0) (h : LocalTest N w (slice D T ⟨J,u⟩ ⟨J,u⟩)) (m : ℕ) :
    (T ^ m) (copyAt M u u (a,a)) (copyAt M u u (a,a)) = (N / w) ^ m := by
  change slice D (T ^ m) ⟨J,u⟩ ⟨J,u⟩ (a,a) (a,a) = _
  rw [slice_power hT]
  exact power_entry hw h a m

end LeanK6.TracePairing
