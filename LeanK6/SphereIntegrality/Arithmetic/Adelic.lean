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

public import LeanK6.SphereIntegrality.Arithmetic.Extend

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # An adelic criterion including transcendental coefficients -/
noncomputable section
open Cardinal Polynomial
open scoped Cardinal Polynomial
namespace LeanK6.PeriodMaps.Puncture.Arithmetic
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

theorem large_transcendental :
    ∃ t : PadicAlgCl 2, ¬IsIntegral ℚ t ∧ 1 < ‖t‖ := by
  let L := PadicAlgCl 2
  have h : ¬∀ x : L, IsAlgebraic ℚ x := by
    intro h
    letI : Algebra.IsAlgebraic ℚ L := ⟨h⟩
    have hc := Algebra.IsAlgebraic.cardinalMk_le_max ℚ L
    rw [mk_eq_aleph0 ℚ,max_self,padic_closure_card] at hc
    exact aleph0_lt_continuum.not_ge hc
  obtain ⟨x,hx⟩ := not_forall.mp h
  rcases lt_or_ge 1 ‖x‖ with h|h
  · exact ⟨x,fun e => hx (isAlgebraic_iff_isIntegral.mpr e),h⟩
  let c : L := (2:L)⁻¹
  have hc : 1 < ‖c‖ := by
    have hi : ‖(2:L)‖ < 1 := by
      simpa only [L,map_ofNat] using (PadicAlgCl.norm_extends 2 (2:ℚ_[2])).trans_lt
        (by simpa using (Padic.norm_p_lt_one (p:=2)))
    rw [show c = (2:L)⁻¹ from rfl,norm_inv,one_lt_inv₀ (norm_pos_iff.mpr (two_ne_zero (α:=L)))]
    exact hi
  refine ⟨x+c,?_,?_⟩
  · intro e
    have ca : IsAlgebraic ℚ c := by
      simpa only [c,map_ofNat] using (isAlgebraic_algebraMap (A:=L) (2:ℚ)).inv
    apply hx
    simpa using (isAlgebraic_iff_isIntegral.mpr e).sub ca
  by_contra! g
  have e := IsUltrametricDist.norm_add_le_max (x+c) (-x)
  rw [show x+c + -x = c by abel,norm_neg] at e
  exact hc.not_ge (e.trans (max_le g h))

theorem rat_integer (z : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖(algebraMap ℚ (PadicAlgCl p)) z‖ ≤ 1) :
    z ∈ Set.range (algebraMap ℤ ℚ) := by
  refine ⟨z.num,(Rat.den_eq_one_iff z).mp ?_⟩
  by_contra hd
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  letI : Fact p.Prime := ⟨hp⟩
  have hn : ‖(z.num : ℚ_[p])‖ = 1 := by
    rw [← norm_natAbs,Padic.norm_natCast_eq_one_iff]
    exact (z.reduced.of_dvd_right hpd).symm
  have e : ‖(z : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicAlgCl.norm_extends p,map_ratCast]
    simpa using h p
  rw [Rat.cast_def,norm_div,hn,one_div] at e
  have hlt := (Padic.norm_natCast_lt_one_iff (p:=p)).mpr hpd
  exact (one_lt_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero (R:=ℚ_[p]).mpr z.den_ne_zero))).mpr hlt
    |>.not_ge e

def ball (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := norm_one.le
  zero_mem' := norm_zero.le.trans zero_le_one
  mul_mem' a b := by rw [Set.mem_setOf_eq,norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  neg_mem' a := (norm_neg _).le.trans a

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem integral_of_padic (hk : #K = 𝔠) {x : K}
    (h : ∀ (p : ℕ) [Fact p.Prime] (σ : K ≃+* PadicAlgCl p), ‖σ x‖ ≤ 1) :
    IsIntegral ℤ x := by
  have ha : IsIntegral ℚ x := by
    by_contra e
    obtain ⟨t,ht,hl⟩ := large_transcendental
    obtain ⟨σ,hσ⟩ := specialize hk (padic_closure_card 2)
      ((minpoly.eq_zero e).trans (minpoly.eq_zero ht).symm)
    exact hl.not_ge (hσ ▸ h 2 σ)
  let f := minpoly ℚ x
  have hm : f.Monic := minpoly.monic ha
  have hl : f ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
    apply (lifts_iff_coeff_lifts f).mpr
    intro n
    apply rat_integer
    intro p hp
    let L := PadicAlgCl p
    let R := ball L
    let g := f.map (algebraMap ℚ L)
    have hb : g ∈ Polynomial.lifts (algebraMap R L) := by
      apply (IsAlgClosed.splits g).mem_lift_of_roots_mem_range (hm.map _) (algebraMap R L)
      intro a ah
      have ae : aeval a f = 0 := by
        rw [aeval_def,← eval_map]
        exact isRoot_of_mem_roots ah
      obtain ⟨σ,e⟩ := specialize hk (padic_closure_card p)
        ((minpoly.eq_iff_aeval_minpoly_eq_zero ha).mpr ae)
      exact ⟨⟨a,show ‖a‖ ≤ 1 from e ▸ h p σ⟩,rfl⟩
    obtain ⟨b,be⟩ := (lifts_iff_coeff_lifts _).mp hb n
    rw [← coeff_map,← be]
    exact b.property
  obtain ⟨g,e⟩ := (lifts_iff_set_range _).mp hl
  refine ⟨g,monic_of_injective (f:=algebraMap ℤ ℚ) Int.cast_injective (e.symm ▸ hm),?_⟩
  rw [← aeval_def,← aeval_map_algebraMap ℚ x,e]
  exact minpoly.aeval ℚ x

def normAt {p : ℕ} [Fact p.Prime] (σ : K ≃+* PadicAlgCl p) :
    NontriviallyNormedField K := by
  letI := NormedField.induced K (PadicAlgCl p) σ σ.injective
  apply NontriviallyNormedField.mk
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  refine ⟨σ.symm (algebraMap ℚ_[p] (PadicAlgCl p) x),?_⟩
  change 1 < ‖σ (σ.symm _)‖
  rw [σ.apply_symm_apply,PadicAlgCl.norm_extends]
  exact hx

theorem ultraAt {p : ℕ} [Fact p.Prime] (σ : K ≃+* PadicAlgCl p) :
    letI := normAt σ
    IsUltrametricDist K := by
  letI := normAt σ
  exact ⟨fun x y z => IsUltrametricDist.dist_triangle_max (σ x) (σ y) (σ z)⟩

end LeanK6.PeriodMaps.Puncture.Arithmetic
