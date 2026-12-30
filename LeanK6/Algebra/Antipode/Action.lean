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

public import LeanK6.Algebra.Antipode.SimpleAction

public section

/-!
# Diagonal matrix coefficients for §7.2

U is the dual-first word V* ⊗ V. Moving the last trace factor to
the front gives the left antipode identity μ(S ⊗ id) Δ.
-/

noncomputable section
namespace LeanK6.LocalBridge
open Matrix LeanK6.GroundField LeanK6.TracePairing

variable {K : Type*} [Field K]
section Products
variable {X : Type*} [Fintype X] [DecidableEq X] {t : Table X} {x : Slot X → K}

/-- Composition of right multiplication matrices reverses the product. -/
theorem rightMul_product (hx : Valid t x) (a b : X) :
    rightMul x a * rightMul x b = ∑ h, comul x h b a • rightMul x h := by
  obtain ⟨_,_,_,_,hco,_,_,_,_⟩ := hx
  ext i j
  simpa only [rightMul, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_comm] using hco i j b a

/-- Basis of the dual centered on a coefficient function. -/
@[expose] def coefficient (x : Slot X → K) (f : X → K) : Matrix X X K :=
  ∑ h, f h • rightMul x h

theorem coefficient_product (hx : Valid t x) (f g : X → K) :
    coefficient x f * coefficient x g =
      coefficient x (fun h => ∑ a, ∑ b, comul x h a b * g a * f b) := by
  simp only [coefficient, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, rightMul_product hx, Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h _ => ?_
  congr 1
  ac_rfl

end Products
end LeanK6.LocalBridge

namespace LeanK6.TraceBounds
open Matrix LeanK6.GroundField LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ} {d m : Fin n → ℕ}
variable {x : Slot (BlockIx d) → K}

section Cyclic
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V]

/-- Trace of the sandwich operator on commuting arguments. -/
theorem cyclic_test (A C : J → Matrix V V K) (e : K)
    (h : (∑ a, C a * A a) = e • (1 : Matrix V V K))
    (f g : Matrix V V K) (hf : ∀ a, f * A a = A a * f) :
    trace (f * (∑ a, A a * g * C a)) = e * trace (f*g) := by
  have step (a : J) :
      trace (f * (A a * g * C a)) = trace ((C a * A a) * (f * g)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hf,
      Matrix.trace_mul_comm (_ * g) (C a)]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sum, Matrix.trace_sum, step]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, h, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

end Cyclic

/-- Action of S on one leg. -/
@[expose] def first (m : Fin n → ℕ) (x : Slot (BlockIx d) → K) (a : BlockIx d) :
    Matrix (Coord d m) (Coord d m) K :=
  ∑ c, antipode x a c • rho K m c

/-- At fixed first output leg a of Δ(h), contract the second leg. -/
@[expose] def second (m : Fin n → ℕ) (x : Slot (BlockIx d) → K) (h a : BlockIx d) :
    Matrix (Coord d m) (Coord d m) K :=
  ∑ b, comul x h a b • rho K m b

theorem first_second (m : Fin n → ℕ) (hx : Valid (matrixTable d) x) (h : BlockIx d) :
    (∑ a, first m x a * second m x h a) =
      counit x h • (1 : Matrix (Coord d m) (Coord d m) K) := by
  obtain ⟨_,_,_,_,_,_,_,hs,_⟩ := hx
  conv_rhs => rw [← rho_unit (d := d) m]
  simp only [first, second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, rho_mul, Finset.smul_sum, smul_smul]
  conv_rhs =>
    enter [2, z]
    rw [← hs h z]
    simp only [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem second_commutes (m : Fin n → ℕ) (x : Slot (BlockIx d) → K)
    (f : Blocks (SimpleCoord m) K) (h a : BlockIx d) :
    amplify (SimpleCoord d) f * second m x h a =
      second m x h a * amplify (SimpleCoord d) f := by
  simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    rho_commute]

/-- Matrix on U = V* ⊗ V. Index the dual factor first. -/
@[expose] def uAction (m : Fin n → ℕ) (x : Slot (BlockIx d) → K) (h : BlockIx d) :
    Matrix (Coord d m × Coord d m) (Coord d m × Coord d m) K :=
  ∑ a, (first m x a)ᵀ ⊗ₖ second m x h a

/-- Action on B = H*, using right multiplication by the matrix coefficient.
The ordinary basis vector of the dual factor of U^* pairs with the second
factor of U. In particular the index at the matrix row is (c,a), not (a,c). -/
@[expose] def diagonal (m : Fin n → ℕ) (x : Slot (BlockIx d) → K) :=
  assemble (actionProbe (second m x) (fun _ => first m x) (rightMul x))

theorem diagonal_insertion (m : Fin n → ℕ) (hx : Valid (matrixTable d) x)
    (f g : Blocks (SimpleCoord m) K) :
    insertion (diagonal m x) (amplify (SimpleCoord d) f) (amplify (SimpleCoord d) g) =
      trace (amplify (SimpleCoord d) f * amplify (SimpleCoord d) g) •
        (1 : Matrix (BlockIx d) (BlockIx d) K) := by
  unfold diagonal
  rw [insertion_assemble]
  generalize hf : amplify (SimpleCoord d) f = F
  generalize hg : amplify (SimpleCoord d) g = G
  change (∑ h, trace (F * (∑ a, second m x h a * G * first m x a)) • rightMul x h) = _
  conv_rhs => rw [← rightMul_counit _ x hx, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [cyclic_test _ _ _ (first_second m hx h) F G (hf ▸ second_commutes m x f h),
    mul_comm, mul_smul]

private theorem probe {V : Type*} [Fintype V] [DecidableEq V]
    (A C : Matrix V V K) (a b c d : V) :
    trace (single c a 1 * (A * single d b 1 * C)) = C b c * A a d := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
    Matrix.trace_single_mul, one_mul, mul_one, smul_eq_mul, mul_comm]

theorem diagonal_entry (m : Fin n → ℕ) (x : Slot (BlockIx d) → K)
    (u z : Coord d m × Coord d m) :
    diagonal m x u z = coefficient x (fun h =>
      uAction m x h (u.1,z.1) (z.2,u.2)) := by
  change (∑ h, trace (single u.1 z.1 1 * (∑ a,
    second m x h a * single u.2 z.2 1 * first m x a)) • rightMul x h) = _
  simp only [coefficient, Matrix.mul_sum, Matrix.trace_sum, probe, uAction,
    Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply]

theorem copy_inclusion (m : Fin n → ℕ) (K : Type*) [Field K]
    {i j : Fin n} (u : SimpleCoord d i) (t : SimpleCoord d j) :
    incl (copyAt (D := SimpleCoord d) (SimpleCoord m) u t) K =
    injCol (Copies d m) K ⟨i,u⟩ ⊗ₖ injCol (Copies d m) K ⟨j,t⟩ := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [Matrix.kronecker_apply, injCol_apply, incl, Matrix.of_apply, copyAt,
    Function.Embedding.coeFn_mk, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Commutation with the two tensor factors of H is sufficient for
the compression theorem.  No commutation with the full End(V ⊗ V)
matrix algebra is required. -/
theorem commutes_of_equivariant
    {T : Matrix (Coord d m × Coord d m) (Coord d m × Coord d m) K}
    (h : ∀ u v : BlockIx d, T * (rho K m u ⊗ₖ rho K m v) =
      (rho K m u ⊗ₖ rho K m v) * T) :
    CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m) T := by
  intro i j u u' t t'
  have e := h ⟨i,u,u'⟩ ⟨j,t,t'⟩
  simp only [rho, Matrix.mul_kronecker_mul] at e
  rw [copy_inclusion, copy_inclusion]
  exact e

end LeanK6.TraceBounds
