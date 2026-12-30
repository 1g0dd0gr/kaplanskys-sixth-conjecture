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

public import LeanK6.Algebra.Double.Legs
public import LeanK6.Algebra.Double.AntiScalar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Hopf identities on the two sets of generators -/

noncomputable section
namespace LeanK6.TraceBounds

open Module LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double

variable {K H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  (b : Basis ι K H) {t : Table ι} (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

def baseLeg (t : Table ι) (x : Slot ι → K) : Leg ι K :=
  ⟨fun i j k => (t.mulCoeff i j k : K),fun i => (t.unitCoeff i : K),
    comul x,counit x,antipode x⟩

def dualLeg (t : Table ι) (x : Slot ι → K) : Leg ι K :=
  ⟨fun i j k => comul x k j i, counit x, fun i j k => (t.mulCoeff j k i : K),
    fun i => (t.unitCoeff i : K), fun i j => antipode x j i⟩

include hs in
private theorem square (i r : ι) :
    (∑ a, antipode (read b) i a * antipode (read b) a r) =
      if i = r then 1 else 0 := by
  have h : HopfAlgebra.antipode K (b i) = ∑ a, antipode (read b) i a • b a :=
    (b.sum_repr _).symm
  have he := congrArg (b.coord r) (hs (b i))
  rw [h] at he
  simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply] at he
  exact he

include hb hs

theorem baseLeg_laws : (baseLeg t (read b)).Laws := by
  obtain ⟨_,_,_,_,hd,hl,hr,sl,sr⟩ := read_valid b hb
  refine ⟨hd,?_,?_,sl,sr,square b hs⟩
  · intro i a
    simpa only [baseLeg,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hl i a
  · intro i a
    simpa only [baseLeg,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hr i a

theorem dualLeg_laws : (dualLeg t (read b)).Laws := by
  have product (i j : ι) : b i * b j = ∑ r, (t.mulCoeff i j r : K) • b r := by
    simp only [← hb.2]
    exact (b.sum_repr _).symm
  have unit : (1 : H) = ∑ r, (t.unitCoeff r : K) • b r := by
    simp only [← hb.1]
    exact (b.sum_repr _).symm
  refine ⟨?_,?_,?_,dualSLeft b hb hs,dualSRight b hb hs,?_⟩
  · intro i a c d
    have he := congrArg (b.coord i) (mul_assoc (b a) (b c) (b d))
    rw [product a c,product c d] at he
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      map_sum,map_smul,smul_eq_mul,hb.2] at he
    simpa only [dualLeg,mul_comm] using he
  · intro i a
    have he := congrArg (b.coord i) (one_mul (b a))
    rw [unit] at he
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,hb.2] at he
    simpa only [dualLeg,mul_comm,Basis.coord_apply,Basis.repr_self_apply,eq_comm] using he
  · intro i a
    have he := congrArg (b.coord i) (mul_one (b a))
    rw [unit] at he
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,hb.2] at he
    simpa only [dualLeg,mul_comm,Basis.coord_apply,Basis.repr_self_apply,eq_comm] using he
  · intro i r
    simpa only [dualLeg,mul_comm,eq_comm] using square b hs r i

end LeanK6.TraceBounds
