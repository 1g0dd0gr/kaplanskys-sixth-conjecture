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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Polynomial
open scoped Topology

namespace LeanK6.SphereDescent

/-- Recover the derivative from a factorization of the increment. Only continuity of
the cofactor at the base point is needed, since the increment vanishes there. -/
private theorem differentiable_of_factored {f p q : ℂ → ℂ} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) (hq : ContinuousAt q z) (hn : q z ≠ 0)
    (h : ∀ t, p t = (f z - f t) * q t) : DifferentiableAt ℂ f z := by
  have hq' : Tendsto q (𝓝[≠] z) (𝓝 (q z)) := hq.tendsto.mono_left nhdsWithin_le_nhds
  have hd : HasDerivAt f (-(deriv p z / q z)) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hp' := hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt
    refine (hp'.div hq' hn).neg.congr' ?_
    filter_upwards [hq'.eventually_ne hn] with t ht
    change -(slope p z t / q t) = slope f z t
    rw [slope_def_field, slope_def_field, h t, h z, sub_self, zero_mul, sub_zero,
      div_right_comm, mul_div_cancel_right₀ _ ht, ← neg_div, neg_sub]
  exact hd.differentiableAt

/-- A continuous branch of a simple root is analytic when the coefficients are analytic.
The branches other than the selected one may coincide with each other. -/
theorem analytic_simple {G : Type} [Fintype G] (u : G → ℂ → ℂ) (x : ℂ) (i : G)
    (cont : ∀ᶠ z in 𝓝 x, ∀ g, ContinuousAt (u g) z)
    (sep : ∀ g, g ≠ i → u g x ≠ u i x)
    (an : ∀ k : ℕ, AnalyticAt ℂ (fun z => (∏ g : G, (X - C (u g z)) : ℂ[X]).coeff k) x) :
    AnalyticAt ℂ (u i) x := by
  classical
  let P : ℂ → ℂ[X] := fun t => ∏ g : G, (X - C (u g t))
  -- Intersect only the finitely many neighborhoods needed for the coefficients.
  have hd : ∀ᶠ z in 𝓝 x, ∀ k ∈ Finset.range (Fintype.card G + 1),
      DifferentiableAt ℂ (fun t => (P t).coeff k) z := by
    rw [eventually_all_finset]
    exact fun k _ => Complex.analyticAt_iff_eventually_differentiableAt.mp (an k)
  have hs : ∀ᶠ z in 𝓝 x, ∀ g ∈ Finset.univ.erase i, u g z ≠ u i z := by
    rw [eventually_all_finset]
    intro g hg
    exact ((cont.self_of_nhds g).ne_iff_eventually_ne (cont.self_of_nhds i)).mp
      (sep g (Finset.mem_erase.mp hg).1)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [cont, hd, hs] with z hz hcoeff hsep
  -- Freeze the evaluation point while the coefficients vary with t.
  let w := u i z
  have hP : DifferentiableAt ℂ (fun t => (P t).eval w) z := by
    have hdeg (t : ℂ) : (P t).natDegree = Fintype.card G :=
      natDegree_finsetProd_X_sub_C_eq_card Finset.univ (fun g => u g t)
    simp only [eval_eq_sum_range, hdeg]
    exact DifferentiableAt.fun_sum fun k hk => (hcoeff k hk).mul_const (w ^ k)
  let q : ℂ → ℂ := fun t => ∏ g ∈ Finset.univ.erase i, (w - u g t)
  have hq : ContinuousAt q z :=
    tendsto_finsetProd (f := fun g t => w - u g t) (a := fun g => w - u g z)
      (Finset.univ.erase i) fun g _ => tendsto_const_nhds.sub (hz g).tendsto
  have hn : q z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg => sub_ne_zero.mpr (hsep g hg).symm
  refine differentiable_of_factored hP hq hn ?_
  intro t
  simp only [P, eval_prod, eval_sub, eval_X, eval_C]
  exact (Finset.mul_prod_erase Finset.univ (fun g => w - u g t) (Finset.mem_univ i)).symm

end LeanK6.SphereDescent
