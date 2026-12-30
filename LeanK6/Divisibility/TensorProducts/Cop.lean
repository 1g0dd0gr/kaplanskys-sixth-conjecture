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

public import LeanK6.Divisibility.TensorProducts.Table
public import LeanK6.TensorNorms.Filtrations.Rebuild
public import LeanK6.Algebra.Antipode.Equivariance
public import LeanK6.Algebra.Double.AntiScalar
public import LeanK6.Algebra.Double.Semisimple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Involutivity and existence of the reversed exterior Hopf algebra. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half Module
open scoped TensorProduct
set_option maxHeartbeats 900000
variable {K H ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
  {t : Table ι}

variable [Ring H] [HopfAlgebra K H] [DecidableEq ι]
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

omit [DecidableEq ι] in
include hb hs in
theorem reverse_right (i a : ι) :
    ∑ u, ∑ v, ∑ w, comul (read b) i v u * antipode (read b) v w *
      (t.mulCoeff u w a : K) = counit (read b) i * (t.unitCoeff a : K) := by
  have mul (j : ι) (x : H) :
      b.coord a (b j * x) = ∑ w, b.coord w x * (t.mulCoeff j w a : K) := by
    have e : x = ∑ k, b.coord k x • b k := (b.sum_repr x).symm
    conv_lhs => rw [e]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,hb.2]
  have e := congrArg (b.coord a) (Coregular.reverse hs (expansion b (b i)))
  simp only [expansion,Fintype.sum_prod_type,map_smul,mul_smul_comm,map_sum,
    smul_eq_mul,mul,hb.1,Finset.mul_sum,← mul_assoc] at e
  rw [Finset.sum_comm] at e
  exact e

include hb hs in
theorem cop_valid : Valid t (cop (read b)) := by
  rcases read_valid b hb with ⟨h1,h2,h3,h4,h5,h6,h7,_,_⟩
  refine ⟨?_,?_,h3,h4,?_,h7,h6,?_,reverse_right b hb hs⟩
  · intro a c
    exact (h1 c a).trans (mul_comm ..)
  · intro i j a c
    refine (h2 i j c a).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
    exact mul_right_comm _ _ _
  · intro i a c d
    exact (h5 i d c a).symm
  · intro i a
    simp only [mul_assoc]
    exact read_reverse b hb hs i a

theorem grid_involutive [DecidableEq κ] (x : Slot ι → K) (y : Slot κ → K)
    (hx : Diagonal.InvolutiveTable x) (hy : Diagonal.InvolutiveTable y) :
    Diagonal.InvolutiveTable (grid x y) := by
  rintro ⟨a,b'⟩ ⟨c,d⟩
  have h := congrArg₂ (· * ·) (hx a c) (hy b' d)
  simp only [sum_prod] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_mul_mul_comm _ _ _ _
  · by_cases e : a = c <;> simp [e]

include hs in
theorem involutive_read : Diagonal.InvolutiveTable (read b) := by
  intro a c
  let S := HopfAlgebra.antipode K (A := H)
  have h : S (b a) = ∑ z, b.coord z (S (b a)) • b z := (b.sum_repr _).symm
  have he := congrArg (b.coord c) (hs (b a))
  change b.coord c (S (S (b a))) = _ at he
  rw [h] at he
  simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply] at he
  exact he

include hs hb in
theorem exists_exterior :
    letI := hopfOfTable (b.tensorProduct b) (times t t) (grid (read b) (cop (read b)))
      (times_fits b b hb hb) (grid_valid (read_valid b hb) (cop_valid b hb hs))
    read (b.tensorProduct b) = grid (read b) (cop (read b)) ∧
      Function.Involutive (HopfAlgebra.antipode K (A := H ⊗[K] H)) := by
  let be := b.tensorProduct b
  let x := grid (read b) (cop (read b))
  have hbe := times_fits b b hb hb
  have hv := grid_valid (read_valid b hb) (cop_valid b hb hs)
  letI := hopfOfTable be (times t t) x hbe hv
  have he : read be = x := read_rebuild be hbe x hv
  refine ⟨he,Diagonal.involutive_of_table be ?_⟩
  change Diagonal.InvolutiveTable (read be)
  rw [he]
  exact grid_involutive (read b) (cop (read b)) (involutive_read b hs) (involutive_read b hs)

end LeanK6.TraceBounds.External
