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

public import LeanK6.Algebra.TracePairing

@[expose] public section
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace LeanK6.TracePairing
open Matrix LeanK6.GroundField LeanK6.LocalBridge Module
open scoped Matrix Kronecker

variable {K : Type} [Field K]

section OriginalRaw
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
variable {D M : I → Type}
variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem full_mul_incl_entry {A B : Type} [Fintype A] [DecidableEq A]
    (e : B ↪ A) (T : Matrix A A K) (r : A) (s : B) :
    (T * incl e K) r s = T r (e s) := by
  simp [Matrix.mul_apply,incl]

theorem amplify_pair_columns (f g : Blocks M K) {i j : I} (u : D i) (t : D j) :
    (amplify D f ⊗ₖ amplify D g) * incl (copyAt M u t) K =
      incl (copyAt M u t) K * (f i ⊗ₖ g j) := by
  ext ⟨⟨z,a⟩,⟨w,b⟩⟩ ⟨c,e⟩
  rw [full_mul_incl_entry,Matrix.kronecker_apply,Matrix.mul_apply]
  by_cases hz : z = ⟨i,u⟩
  · by_cases hw : w = ⟨j,t⟩
    · subst z; subst w
      simp [amplify,copyAt,incl,Fintype.sum_prod_type,Prod.mk.injEq,ite_and]
    · have e0 := Matrix.blockDiagonal'_apply_ne (fun z : Sigma D => g z.fst) b e hw
      simp [amplify,copyAt,incl,Fintype.sum_prod_type,Prod.mk.injEq,hw,e0]
  · have e0 := Matrix.blockDiagonal'_apply_ne (fun z : Sigma D => f z.fst) a c hz
    simp [amplify,copyAt,incl,Fintype.sum_prod_type,Prod.mk.injEq,hz,e0]

/-- The multiplicity compressions determine the full operator. Commutation with each
projector keeps every column in its corresponding copy. -/
theorem full_trace_dual_formula
    {N : K} {w : I → K} {T : Raw D M K} {A : PairBlocks M K}
    (hT : CommutesWithUnits T) (hA : ∀ z t : Sigma D, slice D T z t = A z.1 t.1)
    (hw : ∀ i, w i ≠ 0) (h : HasTraceIdentity N w A)
    {u : Basis Z K (Blocks M K)} {v : Z → Blocks M K} (huv : TraceDual w u v) :
    T = N • ∑ z, amplify D (u z) ⊗ₖ amplify D (v z) := by
  have hwhole : A = fun i j => N • ∑ z, u z i ⊗ₖ v z j := eq_of_trace_dual hw h huv
  let F := N • ∑ z, amplify D (u z) ⊗ₖ amplify D (v z)
  ext r ⟨⟨⟨i,a⟩,b⟩,⟨⟨j,c⟩,d⟩⟩
  let B := incl (copyAt M a c) K
  change T r ((copyAt M a c) (b,d)) = F r ((copyAt M a c) (b,d))
  rw [← full_mul_incl_entry _ T, ← full_mul_incl_entry _ F]
  have hTC : T * B = B * slice D T ⟨i,a⟩ ⟨j,c⟩ := by
    rw [slice_eq_compression]
    have ev := congrArg (fun X => X * B) (hT i j a a c c)
    simpa only [B,Matrix.mul_assoc,incl_leftInverse,Matrix.mul_one] using ev
  have hFC : F * B = B * (N • ∑ z, u z i ⊗ₖ v z j) := by
    simp only [F,Matrix.smul_mul,Matrix.sum_mul,B,amplify_pair_columns,
      Matrix.mul_smul,Matrix.mul_sum]
  rw [hTC,hA,hwhole,hFC]

theorem slice_amplified_sum {N : K} (u v : Z → Blocks M K) (z t : Sigma D) :
    slice D (N • ∑ i, amplify D (u i) ⊗ₖ amplify D (v i)) z t =
      N • ∑ i, u i z.1 ⊗ₖ v i t.1 := by
  ext a b
  simp [slice,amplify,Matrix.kronecker_apply,Matrix.blockDiagonal'_apply_eq]

end OriginalRaw

section Units
variable {n : ℕ} {m : Fin n → ℕ}

def multiplicityUnitBasis (K : Type) [Field K] (m : Fin n → ℕ) :
    Basis (BlockIx m) K (Blocks (SimpleCoord m) K) :=
  splitBasis (AlgEquiv.refl : SplitAlg K m ≃ₐ[K] SplitAlg K m)

def flippedUnit (w : Fin n → K) (a : BlockIx m) : Blocks (SimpleCoord m) K :=
  (w a.1)⁻¹ • multiplicityUnitBasis K m ⟨a.1,a.2.2,a.2.1⟩

theorem multiplicityUnit_at (a : BlockIx m) :
    multiplicityUnitBasis K m a a.1 = Matrix.single a.2.1 a.2.2 1 := by
  ext r s
  change (AlgEquiv.refl : SplitAlg K m ≃ₐ[K] SplitAlg K m)
      (splitBasis AlgEquiv.refl a) a.1 r s = _
  rw [readBasis]
  obtain ⟨i,u,v⟩ := a
  simp [Matrix.single]

theorem multiplicityUnit_at_index (i : Fin n) (u v : Fin (m i)) :
    multiplicityUnitBasis K m (⟨i,u,v⟩ : BlockIx m) i = Matrix.single u v 1 :=
  multiplicityUnit_at ⟨i,u,v⟩

theorem multiplicityUnit_off (a : BlockIx m) (i : Fin n) (h : a.1 ≠ i) :
    multiplicityUnitBasis K m a i = 0 := by
  ext r s
  change (AlgEquiv.refl : SplitAlg K m ≃ₐ[K] SplitAlg K m)
      (splitBasis AlgEquiv.refl a) i r s = _
  rw [readBasis]
  exact ite_eq_right (fun eq => h (congrArg Sigma.fst eq))

theorem multiplicityUnit_dual (w : Fin n → K) (hw : ∀ i, w i ≠ 0) :
    TraceDual w (multiplicityUnitBasis K m) (flippedUnit (m:=m) w) := by
  intro X a
  rw [multiplicityUnitBasis,splitBasis_repr]
  rw [Fintype.sum_eq_single a.1]
  · change X a.1 a.2.1 a.2.2 =
      w a.1 * trace (X a.1 * ((w a.1)⁻¹ • multiplicityUnitBasis K m ⟨a.1,a.2.2,a.2.1⟩ a.1))
    rw [multiplicityUnit_at]
    exact (unit_trace_dual (hw a.1) _ _ _).symm
  · intro i hi
    change w i * trace (X i * ((w a.1)⁻¹ • multiplicityUnitBasis K m ⟨a.1,a.2.2,a.2.1⟩ i)) = 0
    rw [multiplicityUnit_off (K:=K) (⟨a.1,a.2.2,a.2.1⟩ : BlockIx m) i (Ne.symm hi)]
    simp

theorem summed_units_fold (w : Fin n → K) (N : K) (J : Fin n) :
    N • (∑ a : BlockIx m, multiplicityUnitBasis K m a J ⊗ₖ flippedUnit w a J) =
      (N / w J) • swapMatrix (SimpleCoord m J) K := by
  rw [Fintype.sum_sigma,Fintype.sum_eq_single J]
  · simp only [Fintype.sum_prod_type,flippedUnit,Pi.smul_apply,multiplicityUnit_at_index,
      Matrix.kronecker_smul,← Finset.smul_sum,sum_units,smul_smul,← div_eq_mul_inv]
  · intro i hi
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [multiplicityUnit_off _ _ hi,Matrix.zero_kronecker]

end Units
end LeanK6.TracePairing

namespace LeanK6.TraceBounds
open Matrix LeanK6.GroundField LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {d m : Fin n → ℕ}

theorem raw_eigenvector_from_full_trace (hd : ∀ i, NeZero (d i)) {y : Slot (BlockIx d) → K}
    (J : Fin n) (hm : 0 < m J)
    (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m y)))
    (ht : HasTraceIdentity (((∑ i, d i ^ 2) : ℕ) : K) (fun i => (d i : K))
      (multiplicityBlocks hd m y)) :
    ∃ v : Coord d m × Coord d m → K, v ≠ 0 ∧
      bent (TraceBounds.diagonal m y) *ᵥ v =
        ((((∑ i, d i ^ 2) : ℕ) : K) / (d J : K)) • v := by
  let w := fun i : Fin n => (d i : K)
  let N := (((∑ i, d i ^ 2) : ℕ) : K)
  have hw (i : Fin n) : w i ≠ 0 := Nat.cast_ne_zero.mpr (hd i).out
  have hwhole := full_trace_dual_formula hT (slice_independent hT (anchor hd)) hw ht
    (multiplicityUnit_dual (m:=m) w hw)
  have hs := congrArg (fun T => slice (SimpleCoord d) T ⟨J,anchor hd J⟩ ⟨J,anchor hd J⟩) hwhole
  rw [slice_amplified_sum, summed_units_fold (m:=m) w N J] at hs
  exact raw_eigenvector hT (anchor hd J) ⟨0,hm⟩ (hw J)
    ((local_iff (hw J) _).mpr hs)

end LeanK6.TraceBounds
end
