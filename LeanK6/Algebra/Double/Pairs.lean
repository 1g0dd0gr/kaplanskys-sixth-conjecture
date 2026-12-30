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

public import LeanK6.Algebra.Double.Presented
public import LeanK6.TensorNorms.Filtrations.Dual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Tensor product, trivial representation and dual of the universal pair

We check the defining relations after faithful regular matrix
representations. The resulting maps are algebra homomorphisms
without assuming a coproduct on the presented double.
-/
noncomputable section
namespace LeanK6.Power.Half.Double.Pair
open Module LeanK6.GroundField LeanK6.TraceBounds.Center
open scoped Kronecker TensorProduct
variable {K H ι B C J : Type*} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
  [Ring B] [Algebra K B] [Ring C] [Algebra K C] [Fintype J] [DecidableEq J]

def pull (φ : B →ₐ[K] C) (hφ : Function.Injective φ) (P : Pair t x C)
    (R A : ι → B) (hr : ∀ i, φ (R i) = P.R i) (ha : ∀ i, φ (A i) = P.A i) :
    Pair t x B where
  R := R
  A := A
  unit := by apply hφ; simp only [map_sum,map_smul,map_one,hr]; exact P.unit
  counital := by apply hφ; simp only [map_sum,map_smul,map_one,ha]; exact P.counital
  mul i j := by apply hφ; simp only [map_sum,map_smul,map_mul,hr]; exact P.mul i j
  co i j := by apply hφ; simp only [map_sum,map_smul,map_mul,ha]; exact P.co i j
  mixed i j := by apply hφ; simp only [map_sum,map_smul,map_mul,ha,hr]; exact P.mixed i j

def asPair (R : Action t K J) (A : Coaction x J) (hy : CompatibleActionCoaction R A) :
    Pair t x (Matrix J J K) :=
  ⟨R.mat,A.mat,R.unit,R.mul,A.counital,A.coassoc,hy⟩

def onR (P : Pair t x B) (φ : B →ₐ[K] Matrix J J K) : Action t K J where
  mat i := φ (P.R i)
  unit := by rw [← map_one φ]; simpa only [map_sum,map_smul] using congrArg φ P.unit
  mul i j := by simpa only [map_sum,map_smul,map_mul] using congrArg φ (P.mul i j)

def onA (P : Pair t x B) (φ : B →ₐ[K] Matrix J J K) : Coaction x J where
  mat i := φ (P.A i)
  counital := by rw [← map_one φ]; simpa only [map_sum,map_smul] using congrArg φ P.counital
  coassoc i j := by simpa only [map_sum,map_smul,map_mul] using congrArg φ (P.co i j)

theorem compat (P : Pair t x B) (φ : B →ₐ[K] Matrix J J K) :
    CompatibleActionCoaction (P.onR φ) (P.onA φ) := by
  intro i j
  simpa only [onA,onR,map_sum,map_smul,map_mul] using congrArg φ (P.mixed i j)

theorem regular_tensor (c : Basis J K B) (a d : B) :
    Algebra.leftMulMatrix (c.tensorProduct c) (a ⊗ₜ[K] d) =
      Algebra.leftMulMatrix c a ⊗ₖ Algebra.leftMulMatrix c d := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kronecker_apply,Algebra.leftMulMatrix_eq_repr_mul,
    Basis.tensorProduct_apply,Algebra.TensorProduct.tmul_mul_tmul,Basis.tensorProduct_repr_tmul_apply]
  rw [smul_eq_mul,mul_comm]

def opp (c : Basis J K B) : Bᵐᵒᵖ →ₐ[K] Matrix J J K :=
  (Matrix.transposeAlgEquiv (R := K) (m := J) (α := K)).symm.toAlgHom.comp (AlgHom.op (Algebra.leftMulMatrix c))

theorem opp_app (c : Basis J K B) (z : B) :
    opp c (MulOpposite.op z) = (Algebra.leftMulMatrix c z).transpose := rfl

theorem opp_inj (c : Basis J K B) : Function.Injective (opp c) := by
  intro a d h
  apply MulOpposite.unop_injective
  apply Algebra.leftMulMatrix_injective c
  exact Matrix.transpose_injective h

variable [Ring H] [HopfAlgebra K H] [DecidableEq ι] (b : Basis ι K H)
  (hb : Fits b t) (P : Pair t (read b) B) (c : Basis J K B)

def tensor (hb : Fits b t) (P : Pair t (read b) B) (c : Basis J K B) :
    Pair t (read b) (B ⊗[K] B) := by
  let h := P.compat (Algebra.leftMulMatrix c)
  let hx := read_valid b hb
  refine pull _ (Algebra.leftMulMatrix_injective (c.tensorProduct c))
    (asPair _ _ (CompatibleActionCoaction.tensor b hb hx h h))
    (fun i => ∑ j, ∑ k, comul (read b) i j k • (P.R j ⊗ₜ[K] P.R k))
    (fun i => ∑ j, ∑ k, (t.mulCoeff j k i : K) • (P.A j ⊗ₜ[K] P.A k)) ?_ ?_
  · intro i
    simp only [map_sum,map_smul,regular_tensor]
    rfl
  · intro i
    simp only [map_sum,map_smul,regular_tensor]
    rfl

def trivial (hb : Fits b t) : Pair t (read b) K := by
  let φ := Algebra.leftMulMatrix (Basis.singleton PUnit.{1} K)
  refine pull φ (Algebra.leftMulMatrix_injective _) (asPair _ _ (CompatibleActionCoaction.empty b hb (read_valid b hb)))
    (counit (read b)) (fun j => (t.unitCoeff j : K)) ?_ ?_
  · intro i; rw [← mul_one (counit _ _),← smul_eq_mul,map_smul,map_one]; rfl
  · intro i; rw [← mul_one (t.unitCoeff i : K),← smul_eq_mul,map_smul,map_one]; rfl

def opposite (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Pair t (read b) B) (c : Basis J K B) : Pair t (read b) Bᵐᵒᵖ := by
  let M := Algebra.leftMulMatrix c
  refine pull _ (opp_inj c)
    (asPair _ _ (dual_compatible b hb hs (P.compat M)))
    (fun i => MulOpposite.op (∑ j, antipode (read b) i j • P.R j))
    (fun i => MulOpposite.op (∑ j, antipode (read b) j i • P.A j)) ?_ ?_
  · intro i
    rw [opp_app,map_sum]
    simp only [map_smul]
    exact (dual_entry b hb (P.onR M) i).symm
  · intro i
    rw [opp_app,map_sum]
    simp only [map_smul]
    rfl

end LeanK6.Power.Half.Double.Pair
