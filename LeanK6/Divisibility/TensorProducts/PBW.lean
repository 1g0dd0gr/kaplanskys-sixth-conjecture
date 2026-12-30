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

public import LeanK6.Algebra.Double.Faithful
public import LeanK6.Algebra.Double.Pairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A concrete extractor for both legs of the presented double

The cofree Yetter--Drinfeld object H ⊗ H is enough. Restrict the input
to 1 ⊗ H and compose the output with id ⊗ ε. This sends the ordered
products R_i A_j to the elementary matrices. -/
noncomputable section
set_option maxHeartbeats 600000
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField Matrix
open scoped Kronecker

variable {K H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι]
    [DecidableEq ι] (b : Basis ι K H) {t : Table ι} (hb : Fits b t)

namespace Faithful

def out : Matrix ι (ι × ι) K :=
  Matrix.of fun i k => if i = k.1 then counit (read b) k.2 else 0

def into (K : Type*) [Field K] (t : Table ι) : Matrix (ι × ι) ι K :=
  Matrix.of fun u j => if u.2 = j then (t.unitCoeff u.1 : K) else 0

theorem out_apply (F : Matrix (ι × ι) (ι × ι) K) (i : ι) (k : ι × ι) :
    (out b * F) i k = ∑ v, F (i,v) k * counit (read b) v := by
  simp [out,Matrix.mul_apply,Fintype.sum_prod_type,mul_comm]

theorem into_apply (F : Matrix ι (ι × ι) K) (i j : ι) :
    (F * into K t) i j = ∑ u, (t.unitCoeff u : K) * F i (u,j) := by
  simp [into,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,mul_comm]

theorem out_R (h : ι) :
    out b * ((L b hb).tensor (read_valid b hb) (D b hb)).mat h = (L b hb).mat h * out b := by
  ext i ⟨u,v⟩
  rw [out_apply]
  change (∑ z, ((L b hb).tensor (read_valid b hb) (D b hb)).mat h (i,z) (u,v) *
    counit (read b) z) = _
  simp only [Action.tensor, combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  have eq (a c : ι) :
      (∑ z, comul (read b) h a c * ((L b hb).mat a i u * (D b hb).mat c z v) *
        counit (read b) z) =
      comul (read b) h a c * counit (read b) c * ((L b hb).mat a i u * counit (read b) v) := by
    simp_rw [mul_assoc,← Finset.mul_sum,D_counit]
    ring
  simp only [eq,← Finset.sum_mul,(read_valid b hb).2.2.2.2.2.2.1,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp [out,Matrix.mul_apply,mul_ite]

theorem extract_coaction (a c i j : ι) :
    (out b * ((coaction b hb).mat a ⊗ₖ (coaction b hb).mat c) * into K t) i j =
      ((t.unitCoeff a : K) * (t.unitCoeff i : K)) * (if j = c then 1 else 0) := by
  rw [into_apply]
  simp only [out_apply,Matrix.kronecker_apply,coaction,Matrix.of_apply,
    mul_assoc,← Finset.mul_sum,(read_valid b hb).2.2.2.2.2.2.1,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero]
  simp_rw [← mul_assoc,← Finset.sum_mul,(read_valid b hb).1]

include hb in
theorem unit_left (a j : ι) :
    ∑ i, (t.mulCoeff i j a : K) * t.unitCoeff i = if j = a then 1 else 0 := by
  have hh := congrArg (b.coord a) (congrArg (fun x => x * b j) (b.sum_repr 1))
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,one_mul,
    Basis.coord_apply,Basis.repr_self_apply] at hh
  simpa only [← hb.2,← hb.1,Basis.coord_apply,mul_comm] using hh

theorem unit_right (a j : ι) :
    ∑ i, (t.unitCoeff i : K) * (L b hb).mat j a i = if j = a then 1 else 0 := by
  have hh := congrArg (b.coord a) (congrArg (fun x => b j * x) (b.sum_repr 1))
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_one,
    Basis.coord_apply,Basis.repr_self_apply] at hh
  simp only [L,action,LinearMap.toMatrix_apply,← hb.1,Basis.coord_apply]
  exact hh

theorem out_A (h : ι) :
    out b * ((coaction b hb).tensor (read_valid b hb) (coaction b hb)).mat h * into K t =
      Matrix.of fun i j => (if j = h then 1 else 0) * (t.unitCoeff i : K) := by
  ext i j
  simp only [Coaction.tensor,combine_apply,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    extract_coaction,Matrix.of_apply]
  simp only [← mul_assoc,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.sum_mul,unit_left b hb]

def detected : Pair t (read b) (Matrix (ι × ι) (ι × ι) K) :=
  Pair.asPair _ _ (yd b hb)

theorem extracted (h k : ι) :
    out b * (detected b hb).lift (genR t (read b) h * genA t (read b) k) * into K t =
      Matrix.single h k 1 := by
  rw [map_mul,Pair.liftR,Pair.liftA]
  change out b * (((L b hb).tensor (read_valid b hb) (D b hb)).mat h *
    ((coaction b hb).tensor (read_valid b hb) (coaction b hb)).mat k) * into K t = _
  rw [← Matrix.mul_assoc,out_R,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (out b),out_A]
  ext i j
  rw [Matrix.mul_apply,Matrix.single]
  simp only [Matrix.of_apply]
  by_cases hk : j = k
  · subst j
    simp only [ite_true,one_mul]
    conv_lhs => enter [2,u]; rw [mul_comm]
    rw [unit_right]
    simp
  · simp [hk,Ne.symm hk]


def extraction : Presented t (read b) →ₗ[K] Matrix ι ι K where
  toFun x := out b * (detected b hb).lift x * into K t
  map_add' x y := by simp only [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r x := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem extraction_onto : Function.Surjective (extraction b hb) := by
  intro x
  refine ⟨∑ i, ∑ j, x i j • (genR t (read b) i * genA t (read b) j),?_⟩
  have h (i j) : extraction b hb (genR t (read b) i * genA t (read b) j) = Matrix.single i j 1 :=
    extracted b hb i j
  simp only [map_sum,map_smul,h,Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single x).symm

end Faithful

include hb in
theorem pbw_core : (Fintype.card ι)^2 ≤ finrank K (Presented t (read b)) := by
  let := finite_presented hb
  have h := LinearMap.finrank_range_le (Faithful.extraction b hb)
  rw [LinearMap.range_eq_top.mpr (Faithful.extraction_onto b hb),finrank_top,
    Module.finrank_matrix, Module.finrank_self, mul_one,← pow_two] at h
  exact h

include hb in
theorem pbw (_hs : Function.Involutive (HopfAlgebra.antipode K (A:=H))) :
    (Fintype.card ι)^2 ≤ finrank K (Presented t (read b)) := pbw_core b hb

end LeanK6.Power.Half.Double
