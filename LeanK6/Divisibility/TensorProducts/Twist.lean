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

public import LeanK6.Divisibility.TensorProducts.Maps
public import LeanK6.Divisibility.TensorProducts.Turn
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Anti-multiplicative tensorator on external pairs. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H]
variable (b : Basis ι K H) (hb : Fits b t)
omit [DecidableEq ι] in
include hb in
theorem twisted_mul (g h a : ι) :
    ∑ k, antipode (read b) k a * (t.mulCoeff g h k : K) =
    ∑ i, ∑ j, (t.mulCoeff i j a : K) * antipode (read b) h i * antipode (read b) g j := by
  let S := HopfAlgebra.antipode K (A := H)
  have e := congrArg (b.coord a) (RegularTrace.antipode_product K (b g) (b h))
  have exp (v : H) : v = ∑ i, b.coord i v • b i := (b.sum_repr v).symm
  rw [exp (b g * b h),exp (S (b g)),exp (S (b h))] at e
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,map_smul,smul_mul_assoc,mul_smul_comm,
    smul_eq_mul,hb.2] at e
  refine Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) (e.trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change antipode (read b) g j * (antipode (read b) h i * (t.mulCoeff i j a : K)) = _
  ring

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq Z]

omit [DecidableEq ι] in
include hb in
theorem reversed_merge (B : ι → Matrix V V K) (D : ι → Matrix Z Z K) (a : ι) :
    flipA (read b) (fun k => combine D B (fun g h => (t.mulCoeff g h k : K))) a =
      combine (flipA (read b) D) (flipA (read b) B) (fun i j => (t.mulCoeff j i a : K)) := by
  ext x y
  simp only [flipA,combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kroneckerMap_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have rearrange (f : ι → ι → ι → ι → K) :
      (∑ i, ∑ j, ∑ g, ∑ h, f i j g h) = ∑ g, ∑ h, ∑ i, ∑ j, f i j g h := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun a c : ι × ι => f a.1 a.2 c.1 c.2))
  rw [rearrange]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have r := congrArg (fun z => z * (D g x.1 y.1 * B h x.2 y.2)) (twisted_mul b hb g h a)
  simp only [Finset.sum_mul] at r
  refine Eq.trans ?_ (r.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

omit [DecidableEq ι] in
theorem tensor_merge (A : ι → Matrix U U K) (B : ι → Matrix V V K)
    (C : ι → Matrix W W K) (D : ι → Matrix Z Z K) (f g : ι → ι → K) :
    perm K (turn U V W Z) * (combine (fun i : ι × ι => A i.1 ⊗ₖ B i.2) (fun i => C i.1 ⊗ₖ D i.2)
      (fun i j => f i.1 j.1 * g j.2 i.2)) * perm K (turn U V W Z).symm =
      (combine A C f ⊗ₖ combine D B g) := by
  simp only [combine_apply,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,turnMul]
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end LeanK6.TraceBounds.External
