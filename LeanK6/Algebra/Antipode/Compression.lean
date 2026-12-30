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

public import LeanK6.Algebra.Antipode.Bending

public section

/-!
# Compression to multiplicity spaces

Commutation with the matrix units of a simple factor makes its diagonal
compressions independent of the chosen coordinates. Compression then
commutes with taking powers.
-/

namespace LeanK6.TracePairing
open Matrix

variable {K : Type*} [Field K]
section Compression
variable {V M : Type*}
variable [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

/-- Coordinate inclusion for an injective index map. -/
@[expose] def incl (e : M ↪ V) (K : Type*) [One K] [Zero K] : Matrix V M K :=
  Matrix.of fun x a => if x = e a then 1 else 0

omit [Fintype M] in
theorem incl_leftInverse (e : M ↪ V) :
    (incl e K)ᵀ * incl e K = 1 := by
  ext a b
  simp [incl, Matrix.mul_apply, Matrix.one_apply, eq_comm, Function.swap]

omit [Fintype M] [DecidableEq M] in
theorem compressed_entry (e : M ↪ V) (A : Matrix V V K) (a b : M) :
    ((incl e K)ᵀ * A * incl e K) a b = A (e a) (e b) := by
  simp [incl, Matrix.mul_apply]

/-- The compressed operators agree if T commutes with the matrix unit
sending the e-th copy to the f-th copy. -/
theorem compressed_eq (e f : M ↪ V) (T : Matrix V V K)
    (h : T * (incl f K * (incl e K)ᵀ) = (incl f K * (incl e K)ᵀ) * T) :
    (incl f K)ᵀ * T * incl f K = (incl e K)ᵀ * T * incl e K := by
  have hv := congrArg (fun X => (incl f K)ᵀ * X * incl e K) h
  simp only [Matrix.mul_assoc] at hv
  rw [incl_leftInverse, Matrix.mul_one, ← Matrix.mul_assoc (incl f K)ᵀ (incl f K),
      incl_leftInverse, Matrix.one_mul] at hv
  simpa only [Matrix.mul_assoc] using hv

theorem compressed_power (e : M ↪ V) (T : Matrix V V K)
    (h : T * (incl e K * (incl e K)ᵀ) = (incl e K * (incl e K)ᵀ) * T)
    (m : ℕ) :
    (incl e K)ᵀ * T^m * incl e K = ((incl e K)ᵀ * T * incl e K)^m := by
  have ha : T * incl e K = incl e K * ((incl e K)ᵀ * T * incl e K) := by
    have hv := congrArg (fun X => X * incl e K) h
    simpa only [Matrix.mul_assoc, incl_leftInverse, Matrix.mul_one] using hv
  induction m with
  | zero => simp [incl_leftInverse]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih, Matrix.mul_assoc, Matrix.mul_assoc (T ^ m), ha]
    simp only [Matrix.mul_assoc]

end Compression

variable {I : Type*}
variable {D : I → Type*} {M : I → Type*}

/-- Inclusion of one copy of the multiplicity coordinates into the raw
basis, with prescribed coordinates in each simple representation. -/
@[expose] def copyAt (M : I → Type*) {i j : I} (u : D i) (t : D j) :
    (M i × M j) ↪ (Carrier D M × Carrier D M) where
  toFun a := (⟨⟨i,u⟩,a.1⟩,⟨⟨j,t⟩,a.2⟩)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e

variable [Fintype I] [DecidableEq I]
variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- Commutation with the matrix unit on the two simple coordinates.
The multiplicity indices are left unchanged by that unit. -/
@[expose] def CommutesWithUnits (T : Raw D M K) : Prop :=
  ∀ (i j : I) (u u' : D i) (t t' : D j),
    T * (incl (copyAt M u t) K * (incl (copyAt M u' t') K)ᵀ) =
      (incl (copyAt M u t) K * (incl (copyAt M u' t') K)ᵀ) * T

theorem slice_eq_compression (T : Raw D M K) {i j : I} (u : D i) (t : D j) :
    slice D T ⟨i,u⟩ ⟨j,t⟩ =
      (incl (copyAt M u t) K)ᵀ * T * incl (copyAt M u t) K := by
  ext a b
  rw [compressed_entry]
  rfl

theorem slice_independent {T : Raw D M K} (hT : CommutesWithUnits T)
    (r : ∀ i, D i) (z t : Sigma D) :
    slice D T z t = slice D T ⟨z.1,r z.1⟩ ⟨t.1,r t.1⟩ := by
  obtain ⟨i,u⟩ := z
  obtain ⟨j,v⟩ := t
  rw [slice_eq_compression, slice_eq_compression]
  exact compressed_eq _ _ _ (hT i j u (r i) v (r j))

theorem slice_power {T : Raw D M K} (hT : CommutesWithUnits T)
    {i j : I} (u : D i) (t : D j) (m : ℕ) :
    slice D (T^m) ⟨i,u⟩ ⟨j,t⟩ = (slice D T ⟨i,u⟩ ⟨j,t⟩)^m := by
  rw [slice_eq_compression, slice_eq_compression]
  exact compressed_power _ _ (hT i j u u t t) m

end LeanK6.TracePairing
