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
public import LeanK6.Divisibility.TensorPowers.WordStabilization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Power.Coarse
open Filter Topology

universe u v v'
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type v'} [AddCommGroup W] [Module K W] {w : AddValuation K (WithTop ℝ)}
    {P : Words K V} {Q : Words K W} {C D C' D' : ℝ} {x : V} {y : W} {k : ℕ}

theorem rate_subsequence (hp : Coarse P w C D) (hx : x ≠ 0) (hk : 0 < k) :
    Tendsto (fun n : ℕ => P.seq x (k*n) / n) atTop (𝓝 (k * P.rate C x)) := by
  have hm : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hk) tendsto_id
  refine ((hp.limit hx).comp hm).const_mul (k : ℝ) |>.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

theorem stable_subsequence (hp : Coarse P w C D) (hq : Coarse Q w C' D')
    (x : V) (y : W) (hk : 0 < k) (E : ℝ)
    (h : ∀ n, Q.pure y n ≤ (E : WithTop ℝ) + P.pure x (k*n))
    (h' : ∀ n, P.pure x (k*n) ≤ (E : WithTop ℝ) + Q.pure y n) :
    Q.stable C' y = k • P.stable C x := by
  by_cases hx : x = 0
  · have hy : y = 0 := by
      by_contra hne
      have e := h' 1
      rw [mul_one,hx,hp.zero_power k hk,WithTop.top_le_iff,WithTop.add_eq_top] at e
      exact (hq.first y hne) (e.resolve_left WithTop.coe_ne_top)
    rw [hy,hx,Words.stable_zero,Words.stable_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [succ_nsmul,WithTop.add_top]
  have hy : y ≠ 0 := by
    intro hy
    have e := h 1
    rw [mul_one,hy,hq.zero_power 1 Nat.zero_lt_one,WithTop.top_le_iff,WithTop.add_eq_top] at e
    exact (hp.pure_ne hx k) (e.resolve_left WithTop.coe_ne_top)
  rw [Q.stable_ne_zero hy,P.stable_ne_zero hx,← WithTop.coe_nsmul,nsmul_eq_mul]
  apply congrArg (fun a : ℝ => (a : WithTop ℝ))
  have L := hp.rate_subsequence hx hk
  have M := hq.limit hy
  have T := tendsto_const_div_atTop_nhds_zero_nat E
  apply le_antisymm
  · have H := T.add L
    rw [zero_add] at H
    apply le_of_tendsto_of_tendsto M H
    refine Eventually.of_forall fun n => ?_
    have e := h n
    rw [hq.pure_eq hy,hp.pure_eq hx,← WithTop.coe_add,WithTop.coe_le_coe] at e
    exact (div_le_div_of_nonneg_right e (Nat.cast_nonneg n)).trans_eq (add_div _ _ _)
  have H := T.add M
  rw [zero_add] at H
  apply le_of_tendsto_of_tendsto L H
  refine Eventually.of_forall fun n => ?_
  have e := h' n
  rw [hq.pure_eq hy,hp.pure_eq hx,← WithTop.coe_add,WithTop.coe_le_coe] at e
  exact (div_le_div_of_nonneg_right e (Nat.cast_nonneg n)).trans_eq (add_div _ _ _)

end LeanK6.Power.Coarse
end
