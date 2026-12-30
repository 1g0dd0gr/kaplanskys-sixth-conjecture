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

public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

/-! # Both antipode contractions on the dual generators -/
noncomputable section
namespace LeanK6.TraceBounds

open Module LeanK6.GroundField LeanK6.Power.Half

variable {K H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι]
    (b : Basis ι K H) {t : Table ι} (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

include hb hs

theorem dualSLeft (h r : ι) :
    (∑ a, ∑ c, ∑ j, (t.mulCoeff a c h : K) * antipode (read b) j a *
        comul (read b) r c j) = (t.unitCoeff h : K) * counit (read b) r := by
  rw [mul_comm (t.unitCoeff h : K),← read_reverse b hb hs r h]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,c]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem dualSRight (h r : ι) :
    (∑ a, ∑ c, ∑ j, (t.mulCoeff a c h : K) * antipode (read b) j c *
        comul (read b) r j a) = (t.unitCoeff h : K) * counit (read b) r := by
  let q := expansion b (b r)
  have hr : ∑ i ∈ q.index, q.right i * HopfAlgebra.antipode K (q.left i) =
      Coalgebra.counit (R := K) (b r) • (1:H) := by
    have he := congrArg (HopfAlgebra.antipode K) (HopfAlgebra.sum_mul_antipode_eq_smul q)
    simpa only [map_sum,LeanK6.RegularTrace.antipode_product K,hs _,map_smul,
      HopfAlgebra.antipode_one] using he
  have mul (a : ι) (x : H) :
      b.coord h (b a * x) = ∑ c, b.coord c x * (t.mulCoeff a c h : K) := by
    have he : x = ∑ i, b.coord i x • b i := (b.sum_repr x).symm
    conv_lhs => rw [he]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,hb.2]
  have hq := congrArg (b.coord h) hr
  simp only [q,expansion,Fintype.sum_prod_type,map_smul,mul_smul_comm,map_sum,
    smul_eq_mul,mul,hb.1,Finset.mul_sum] at hq
  rw [mul_comm (t.unitCoeff h : K)]
  refine Eq.trans ?_ hq
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm _ (comul _ _ _ _),mul_comm (t.mulCoeff a c h : K)]
  rfl

end LeanK6.TraceBounds
