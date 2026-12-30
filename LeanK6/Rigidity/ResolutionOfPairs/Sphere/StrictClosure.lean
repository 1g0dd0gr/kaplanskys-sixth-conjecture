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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Separation.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.SphereResolution

open Polynomial

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- An integral map lifts a complex point whose kernel contains the kernel
of the map. The last hypothesis supplies common representatives of scalars. -/
private theorem lift_point {R : Type*} [CommRing R] (f : R →+* A) (g : R →+* ℂ)
    (hf : f.IsIntegral) (hker : RingHom.ker f ≤ RingHom.ker g)
    (hscalar : ∀ c : ℂ, ∃ r, f r = algebraMap ℂ A c ∧ g r = c) :
    ∃ ψ : A →ₐ[ℂ] ℂ, ∀ r, ψ (f r) = g r := by
  let : Algebra R A := f.toAlgebra
  let : Algebra.IsIntegral R A := ⟨hf⟩
  have hk : (⊥ : Ideal A).comap (algebraMap R A) ≤ RingHom.ker g := hker
  have := RingHom.ker_isPrime g
  obtain ⟨Q, _, hprime, hover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker g) (⊥ : Ideal A) hk
  change Q.comap f = RingHom.ker g at hover
  -- The two maps agree in the residue domain because each r agrees with
  -- a representative of g r modulo the contracted prime.
  have he (r : R) : Ideal.Quotient.mk Q (f r) = algebraMap ℂ (A ⧸ Q) (g r) := by
    obtain ⟨s, hs, hgs⟩ := hscalar (g r)
    change Ideal.Quotient.mk Q (f r) = Ideal.Quotient.mk Q (algebraMap ℂ A (g r))
    rw [← hs, Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, hover, RingHom.mem_ker,
      map_sub, hgs, sub_self]
  have heq : (Ideal.Quotient.mk Q).comp f = (algebraMap ℂ (A ⧸ Q)).comp g :=
    RingHom.ext he
  have hint : (algebraMap ℂ (A ⧸ Q)).IsIntegral := by
    apply RingHom.IsIntegral.tower_top g
    rw [← heq]
    exact hf.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  let e : ℂ ≃ₐ[ℂ] A ⧸ Q := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ Q))
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ hint)
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun r => ?_⟩
  change e.symm (Ideal.Quotient.mk Q (f r)) = g r
  rw [he]
  exact e.symm_apply_apply (g r)

variable [IsDomain A]

/-- For an integral embedding of an integrally closed base, every root of
the specialized minimal polynomial occurs at a point over the specialization. -/
private theorem lift_minpoly_root {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [IsIntegrallyClosed B] (φ : B →ₐ[ℂ] A)
    (hinj : Function.Injective φ) (hint : φ.toRingHom.IsIntegral)
    (a : A) (y : B →ₐ[ℂ] ℂ) (z : ℂ) :
    letI : Algebra B A := φ.toRingHom.toAlgebra
    ((minpoly B a).map y.toRingHom).IsRoot z →
      ∃ ψ : A →ₐ[ℂ] ℂ, ψ.comp φ = y ∧ ψ a = z := by
  let : Algebra B A := φ.toRingHom.toAlgebra
  have : Module.IsTorsionFree B A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have ha : IsIntegral B a := hint a
  intro hz
  let f : B[X] →+* A := (aeval a).toRingHom
  let g : B[X] →+* ℂ := eval₂RingHom y.toRingHom z
  have hfC (b : B) : f (C b) = φ b := aeval_C a b
  have hgC (b : B) : g (C b) = y b := eval₂_C _ _
  have hf : f.IsIntegral := by
    apply RingHom.IsIntegral.tower_top C
    rw [show f.comp C = φ.toRingHom from RingHom.ext hfC]
    exact hint
  -- The kernel presents B[a] as B[X] modulo the minimal polynomial.
  -- Thus evaluation at the specialized root factors through B[a].
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    unfold f
    rw [minpoly.ker_eval ha, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change eval₂ y.toRingHom z (minpoly B a) = 0
    rw [← eval_map]
    exact hz
  have hsc (c : ℂ) : ∃ r, f r = algebraMap ℂ A c ∧ g r = c := by
    refine ⟨C (algebraMap ℂ B c), ?_, ?_⟩
    · rw [hfC, φ.commutes]
    · rw [hgC, y.commutes]
      rfl
  obtain ⟨ψ, hψ⟩ := lift_point f g hf hker hsc
  refine ⟨ψ, ?_, ?_⟩
  · apply AlgHom.ext
    intro b
    change ψ (φ b) = y b
    rw [← hfC, ← hgC, hψ]
  · have hX := hψ X
    rw [show f X = a from aeval_X a, show g X = z from eval₂_X _ _] at hX
    exact hX

variable {d : ℕ}

/-- A monic relation whose specialized roots are all attained on the
corresponding complex fibers of an integral polynomial projection. -/
theorem finite_projection (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)
    (hinj : Function.Injective φ) (hint : φ.toRingHom.IsIntegral) (a : A) :
    letI : Algebra (MvPolynomial (Fin d) ℂ) A := φ.toRingHom.toAlgebra
    ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧ aeval a P = 0 ∧
      ∀ (y : Fin d → ℂ) (z : ℂ), (P.map (MvPolynomial.aeval y).toRingHom).IsRoot z →
        ∃ ψ : A →ₐ[ℂ] ℂ, ψ.comp φ = MvPolynomial.aeval y ∧ ψ a = z := by
  let : Algebra (MvPolynomial (Fin d) ℂ) A := φ.toRingHom.toAlgebra
  have ha : IsIntegral (MvPolynomial (Fin d) ℂ) a := hint a
  exact ⟨minpoly _ a, minpoly.monic ha, minpoly.aeval _ a,
    fun y z => lift_minpoly_root φ hinj hint a (MvPolynomial.aeval y) z⟩

/-- Every nonzero element divides the image of a nonzero base polynomial. -/
theorem nonzero_base_multiple (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)
    (hint : φ.toRingHom.IsIntegral) (t : A) (ht : t ≠ 0) :
    ∃ b : MvPolynomial (Fin d) ℂ, b ≠ 0 ∧ t ∣ φ b := by
  let : Algebra (MvPolynomial (Fin d) ℂ) A := φ.toRingHom.toAlgebra
  have hi : IsIntegral (MvPolynomial (Fin d) ℂ) t := hint t
  exact hi.isAlgebraic.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ht)

end LeanK6.SphereResolution

/-!
# Complex roots of a monic polynomial under specialization

The product of distances counts roots with multiplicity. A nearest root
therefore approaches any prescribed root of the limiting polynomial.
Continuity of the coefficient Cauchy bound gives a uniform bound for every
choice of roots over a convergent sequence of parameters.
-/

noncomputable section

namespace LeanK6.SphereResolution

open Filter
open scoped Topology NNReal

variable {d : ℕ}

/-- Evaluate the multivariate coefficients at a complex parameter. -/
def spec (P : Polynomial (MvPolynomial (Fin d) ℂ)) (y : Fin d → ℂ) : Polynomial ℂ :=
  P.map (MvPolynomial.aeval y).toRingHom

variable {P : Polynomial (MvPolynomial (Fin d) ℂ)}
  {ys : ℕ → Fin d → ℂ} {y : Fin d → ℂ} {z : ℂ}

theorem spec_monic (hP : P.Monic) (y : Fin d → ℂ) : (spec P y).Monic :=
  hP.map _

theorem spec_natDegree (hP : P.Monic) (y : Fin d → ℂ) : (spec P y).natDegree = P.natDegree :=
  hP.natDegree_map _

/-- The specialization has the same number of roots, counted with multiplicity. -/
theorem spec_roots_card (hP : P.Monic) (y : Fin d → ℂ) :
    (spec P y).roots.card = P.natDegree := by
  have hc := (IsAlgClosed.splits (spec P y)).natDegree_eq_card_roots
  rw [spec_natDegree hP] at hc
  exact hc.symm

/-- Forgetting multiplicities gives exactly the solutions of the specialized equation. -/
theorem mem_spec_roots_toFinset (hP : P.Monic) (y : Fin d → ℂ) (z : ℂ) :
    z ∈ (spec P y).roots.toFinset ↔ (spec P y).IsRoot z := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (spec_monic hP y).ne_zero]

theorem spec_roots_toFinset_eq (hP : P.Monic) (y : Fin d → ℂ) :
    (↑(spec P y).roots.toFinset : Set ℂ) = {z | (spec P y).IsRoot z} :=
  Set.ext (mem_spec_roots_toFinset hP y)

theorem finite_spec_isRoot (hP : P.Monic) (y : Fin d → ℂ) :
    {z | (spec P y).IsRoot z}.Finite := by
  rw [← spec_roots_toFinset_eq hP y]
  exact Finset.finite_toSet _

private theorem continuous_parameter_aeval (A : MvPolynomial (Fin d) ℂ) :
    Continuous (fun y : Fin d → ℂ ↦ MvPolynomial.aeval y A) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply i)

theorem continuous_spec_coeff (P : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ℕ) :
    Continuous (fun y ↦ (spec P y).coeff i) := by
  simp only [spec, Polynomial.coeff_map]
  exact continuous_parameter_aeval (P.coeff i)

/-- For fixed `z`, evaluation is continuous in the parameter even without monicity. -/
theorem continuous_spec_eval (P : Polynomial (MvPolynomial (Fin d) ℂ)) (z : ℂ) :
    Continuous (fun y ↦ (spec P y).eval z) := by
  simp only [spec, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_parameter_aeval (P.coeff i)).mul continuous_const

/-- Each occurrence in the multiset of roots contributes one distance factor. -/
theorem norm_spec_eval_eq_prod (hP : P.Monic) (y : Fin d → ℂ) (z : ℂ) :
    ‖(spec P y).eval z‖ = ((spec P y).roots.map fun w ↦ ‖z - w‖).prod := by
  rw [(IsAlgClosed.splits (spec P y)).eval_eq_prod_roots_of_monic (spec_monic hP y) z]
  change normHom ((spec P y).roots.map fun w ↦ z - w).prod = _
  rw [map_multiset_prod, Multiset.map_map]
  rfl

theorem spec_root_distance_prod_tendsto_zero (hP : P.Monic)
    (hy : Tendsto ys atTop (𝓝 y)) (hz : (spec P y).IsRoot z) :
    Tendsto (fun n ↦ ((spec P (ys n)).roots.map fun w ↦ ‖z - w‖).prod) atTop (𝓝 0) := by
  simp only [← norm_spec_eval_eq_prod hP]
  have ht := ((continuous_spec_eval P z).tendsto y).comp hy
  simpa only [Function.comp_apply, Polynomial.IsRoot.def.mp hz, norm_zero] using ht.norm

/-- Pick a root closest to `z` from the finite nonempty set of solutions. -/
theorem exists_nearest_spec_root (hP : P.Monic) (hdeg : 0 < P.natDegree)
    (y : Fin d → ℂ) (z : ℂ) :
    ∃ w : ℂ, (spec P y).IsRoot w ∧ ∀ v, (spec P y).IsRoot v → ‖z - w‖ ≤ ‖z - v‖ := by
  have hpos : 0 < (spec P y).roots.card := by rw [spec_roots_card hP]; exact hdeg
  obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨w, hw, hmin⟩ := (spec P y).roots.toFinset.exists_min_image (fun a ↦ ‖z - a‖)
    ⟨v, Multiset.mem_toFinset.mpr hv⟩
  exact ⟨w, (mem_spec_roots_toFinset hP y w).mp hw,
    fun a ha ↦ hmin a ((mem_spec_roots_toFinset hP y a).mpr ha)⟩

private theorem pow_card_le_distance_prod {s : Multiset ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w ∈ s, r ≤ ‖z - w‖) :
    r ^ s.card ≤ (s.map fun w ↦ ‖z - w‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
      (ih (fun w hw ↦ h w (Multiset.mem_cons.mpr (.inr hw))))
      (pow_nonneg hr _) (norm_nonneg _)

/-- Every root of the limit can be tracked along the entire sequence.
The chosen roots need no simplicity or separability hypothesis. -/
theorem spec_root_tracking (hP : P.Monic) (hy : Tendsto ys atTop (𝓝 y))
    (hz : (spec P y).IsRoot z) :
    ∃ zs : ℕ → ℂ, (∀ n, (spec P (ys n)).IsRoot (zs n)) ∧ Tendsto zs atTop (𝓝 z) := by
  have hdeg : 0 < P.natDegree := by
    rw [← spec_roots_card hP y]
    exact Multiset.card_pos_iff_exists_mem.mpr
      ⟨z, (Polynomial.mem_roots (spec_monic hP y).ne_zero).mpr hz⟩
  choose zs hr hm using fun n ↦ exists_nearest_spec_root hP hdeg (ys n) z
  refine ⟨zs, hr, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have ht := spec_root_distance_prod_tendsto_zero hP hy hz
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε P.natDegree))] with n hn
  have hpow := pow_card_le_distance_prod (s := (spec P (ys n)).roots) (z := z)
    (norm_nonneg (z - zs n)) (fun w hw ↦
      hm n w ((Polynomial.mem_roots (spec_monic hP (ys n)).ne_zero).mp hw))
  rw [spec_roots_card hP] at hpow
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ _ hε.le (hpow.trans_lt hn)

/-- Monicity fixes the leading coefficient and the finite set of coefficient
indices in the Cauchy bound, so that the bound varies continuously. -/
theorem continuous_spec_cauchyBound (hP : P.Monic) :
    Continuous (fun y ↦ (spec P y).cauchyBound) := by
  have hlead (t : Fin d → ℂ) : (spec P t).leadingCoeff = 1 := (spec_monic hP t).leadingCoeff
  simp only [Polynomial.cauchyBound, spec_natDegree hP, hlead, nnNorm_one, div_one]
  refine Continuous.add ?_ continuous_const
  exact Continuous.finset_sup_apply (s := Finset.range P.natDegree)
    (f := fun i t ↦ ‖(spec P t).coeff i‖₊) (fun i _ ↦ (continuous_spec_coeff P i).nnNorm)

/-- A single bound works for all roots of all the specializations in the sequence. -/
theorem spec_roots_uniform_bound (hP : P.Monic) (hy : Tendsto ys atTop (𝓝 y)) :
    ∃ C : ℝ, ∀ n, ∀ w : ℂ, (spec P (ys n)).IsRoot w → ‖w‖ < C := by
  have ht : Tendsto (fun n ↦ (spec P (ys n)).cauchyBound) atTop
      (𝓝 (spec P y).cauchyBound) := ((continuous_spec_cauchyBound hP).tendsto y).comp hy
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨(C : ℝ), fun n w hw ↦ ?_⟩
  have hw' := hw.norm_lt_cauchyBound (spec_monic hP (ys n)).ne_zero
  exact NNReal.coe_lt_coe.mpr (hw'.trans_le (hC (Set.mem_range_self n)))

/-- Any root sequence is bounded, even if the choices of roots do not converge. -/
theorem spec_root_sequence_bounded (hP : P.Monic) (hy : Tendsto ys atTop (𝓝 y))
    {zs : ℕ → ℂ} (hzs : ∀ n, (spec P (ys n)).IsRoot (zs n)) :
    Bornology.IsBounded (Set.range zs) := by
  obtain ⟨C, hC⟩ := spec_roots_uniform_bound hP hy
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hC n _ (hzs n)).le

end LeanK6.SphereResolution
end

namespace LeanK6.SphereResolution

open MvPolynomial

variable {A : Type*} [CommRing A]

/-- Saturation of I by the powers of t. -/
def strictIdeal (I : Ideal A) (t : A) : Ideal A where
  carrier := {f | ∃ n : ℕ, t ^ n * f ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_add]
    apply I.add_mem
    · rw [mul_comm (t ^ m), mul_assoc]
      exact I.mul_mem_left _ hm
    · rw [mul_assoc]
      exact I.mul_mem_left _ hn
  smul_mem' := by
    rintro a f ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact I.mul_mem_left _ hn

theorem strictIdeal_mem {I : Ideal A} {t f : A} :
    f ∈ strictIdeal I t ↔ ∃ n : ℕ, t ^ n * f ∈ I := Iff.rfl

/-- Comparing coefficients in the inverse variable gives qₙ = aⁿz.
Taking n one above the degree of q gives aⁿz = 0. -/
private theorem inverse_coeff_power (a z : A) (q : Polynomial A)
    (h : Polynomial.C z = q * (1 - Polynomial.C a * Polynomial.X)) :
    ∃ n : ℕ, a ^ n * z = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc] at h
  have coeff (n : ℕ) : q.coeff n = a ^ n * z := by
    induction n with
    | zero =>
      have h₀ := congrArg (fun p : Polynomial A ↦ p.coeff 0) h
      simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero,
        sub_zero, pow_zero, one_mul] using h₀.symm
    | succ n ih =>
      have hs := congrArg (fun p : Polynomial A ↦ p.coeff (n + 1)) h
      simp only [Polynomial.coeff_C_succ, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C] at hs
      rw [sub_eq_zero.mp hs.symm, ih, pow_succ]
      ac_rfl
  refine ⟨q.natDegree + 1, ?_⟩
  rw [← coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)

variable {ι : Type*}

/-- The extra variable indexed by none enforces the equation tY = 1. -/
private noncomputable def inverseIdeal (I : Ideal (MvPolynomial ι ℂ))
    (t : MvPolynomial ι ℂ) : Ideal (MvPolynomial (Option ι) ℂ) :=
  Ideal.map (rename (R := ℂ) (some : ι → Option ι)).toRingHom I ⊔
    Ideal.span {1 - rename some t * X none}

/-- Reduce the coefficients modulo I, retaining only the inverse variable. -/
private theorem eliminate_inverse {I : Ideal (MvPolynomial ι ℂ)}
    {t f : MvPolynomial ι ℂ} (hf : rename some f ∈ inverseIdeal I t) :
    f ∈ strictIdeal I t := by
  let π := Ideal.Quotient.mk I
  let c : ℂ →+* Polynomial (MvPolynomial ι ℂ ⧸ I) :=
    Polynomial.C.comp (π.comp MvPolynomial.C)
  let y : Option ι → Polynomial (MvPolynomial ι ℂ ⧸ I) :=
    fun i ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (π (X j)))
  let e := eval₂Hom c y
  have he (p : MvPolynomial ι ℂ) : e (rename some p) = Polynomial.C (π p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, eval₂Hom_C]
      rfl
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, rename_X, eval₂Hom_X', map_mul, map_mul]
      rfl
  have hy : e (X none) = Polynomial.X := by
    rw [eval₂Hom_X']
    rfl
  have hker : Ideal.map (rename (R := ℂ) (some : ι → Option ι)).toRingHom I ≤
      RingHom.ker e := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change e (rename some p) = 0
    have hπ : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [he, hπ, map_zero]
  unfold inverseIdeal at hf
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hf
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv
  have hu₀ : e u = 0 := RingHom.mem_ker.mp (hker hu)
  have h : Polynomial.C (π f) = e q * (1 - Polynomial.C (π t) * Polynomial.X) := by
    rw [← he f, ← huv, map_add, hu₀, zero_add, hq, map_mul, map_sub, map_one, map_mul,
      he, hy]
    exact mul_comm (1 - Polynomial.C (π t) * Polynomial.X) (e q)
  obtain ⟨n, hn⟩ := inverse_coeff_power (π t) (π f) (e q) h
  refine strictIdeal_mem.mpr ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow]
  exact hn

/-- Projecting away the inverse variable lands in the specified principal open. -/
private theorem inverse_point {I : Ideal (MvPolynomial ι ℂ)} {t : MvPolynomial ι ℂ}
    {y : Option ι → ℂ} (hy : y ∈ zeroLocus ℂ (inverseIdeal I t)) :
    y ∘ some ∈ zeroLocus ℂ I ∧ eval (y ∘ some) t ≠ 0 := by
  constructor
  · intro p hp
    change eval (y ∘ some) p = 0
    rw [← eval_rename]
    have hm : rename some p ∈ inverseIdeal I t :=
      Submodule.mem_sup_left (Ideal.mem_map_of_mem
        (rename (R := ℂ) (some : ι → Option ι)).toRingHom hp)
    exact hy _ hm
  · have hm : 1 - rename some t * X none ∈ inverseIdeal I t :=
      Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have he : eval y (1 - rename some t * X none) = 0 := hy _ hm
    rw [map_sub, map_one, map_mul, eval_rename, eval_X] at he
    intro ht
    rw [ht, zero_mul, sub_zero] at he
    exact one_ne_zero he

variable [Finite ι]

/-- The ideal of the points of V(I) where t is nonzero is the radical of the
saturation. Apply the Nullstellensatz with an extra variable for the inverse of t. -/
theorem vanishingIdeal_strictIdeal (I : Ideal (MvPolynomial ι ℂ)) (t : MvPolynomial ι ℂ) :
    vanishingIdeal ℂ {x : ι → ℂ | x ∈ zeroLocus ℂ I ∧ eval x t ≠ 0} =
      (strictIdeal I t).radical := by
  apply le_antisymm
  · intro f hf
    have h : rename some f ∈ vanishingIdeal ℂ (zeroLocus ℂ (inverseIdeal I t)) := by
      intro y hy
      change eval y (rename some f) = 0
      rw [eval_rename]
      exact hf _ (inverse_point hy)
    rw [vanishingIdeal_zeroLocus_eq_radical] at h
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
    rw [← map_pow] at hn
    exact Ideal.mem_radical_iff.mpr ⟨n, eliminate_inverse hn⟩
  · intro f hf x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
    obtain ⟨m, hm⟩ := strictIdeal_mem.mp hn
    have he : eval x (t ^ m * f ^ n) = 0 := hx.1 _ hm
    rw [map_mul, map_pow, map_pow] at he
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left (pow_ne_zero m hx.2))

/-- The zero locus of the saturation is the Zariski closure of the indicated open
part of V(I), expressed as the zero locus of its vanishing ideal. -/
theorem zeroLocus_strictIdeal (I : Ideal (MvPolynomial ι ℂ)) (t : MvPolynomial ι ℂ) :
    zeroLocus ℂ (strictIdeal I t) =
      zeroLocus ℂ (vanishingIdeal ℂ {x : ι → ℂ | x ∈ zeroLocus ℂ I ∧ eval x t ≠ 0}) := by
  rw [vanishingIdeal_strictIdeal]
  exact le_antisymm (le_zeroLocus_iff_le_vanishingIdeal.mpr
    (radical_le_vanishingIdeal_zeroLocus _)) (zeroLocus_anti_mono Ideal.le_radical)

end LeanK6.SphereResolution

namespace LeanK6.SphereSlice

open MvPolynomial

variable {I J : Type} [Fintype I] [Fintype J]

private theorem analytic_eval (p : MvPolynomial I ℂ) (x : I → ℂ) :
    AnalyticAt ℂ (fun z : I → ℂ => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((ContinuousLinearMap.proj (R := ℂ) k).analyticAt x)

omit [Fintype I] in
private theorem addAt (A B : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    (A + B) v = A v + B v := rfl
omit [Fintype I] in
private theorem smulAt (c : ℂ) (A : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    (c • A) v = c • A v := rfl

private theorem jacobian_eval (p : MvPolynomial I ℂ) (x a : I → ℂ) :
    fderiv ℂ (fun z : I → ℂ => eval z p) x a = ∑ i, a i * eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [fderiv_fun_add (analytic_eval p x).differentiableAt (analytic_eval q x).differentiableAt,
      addAt, hp, hq]
  | mul_X p k hp =>
    have hk := hasFDerivAt_apply (𝕜 := ℂ) k x
    simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
    rw [fderiv_fun_mul (analytic_eval p x).differentiableAt hk.differentiableAt, hk.fderiv,
      addAt, smulAt, smulAt,
      ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, hp, add_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (x k), mul_assoc]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · intro i _ hik
        rw [pderiv_X_of_ne hik.symm, map_zero, mul_zero, mul_zero]

variable (f : J → MvPolynomial I ℂ) (x : I → ℂ)

/-- A finite tuple of complex polynomials is analytic at every point. -/
theorem analytic_tuple :
    AnalyticAt ℂ (fun z : I → ℂ => fun j => eval z (f j)) x :=
  AnalyticAt.pi (f := fun j => fun z : I → ℂ => eval z (f j))
    (fun j => analytic_eval (f j) x)

omit [Fintype J] in
/-- The Fréchet derivative acts by the matrix of evaluated formal partial derivatives. -/
theorem jacobian_tuple (a : I → ℂ) (j : J) :
    fderiv ℂ (fun z : I → ℂ => fun j => eval z (f j)) x a j =
      ∑ i, a i * eval x (pderiv i (f j)) := by
  rw [fderiv_pi (φ := fun j => fun z : I → ℂ => eval z (f j))
    (fun j => (analytic_eval (f j) x).differentiableAt), ContinuousLinearMap.pi_apply]
  exact jacobian_eval (f j) x a

/-- A continuous linear equivalence realizing this Jacobian is the strict derivative. -/
theorem strict_tuple (l : (I → ℂ) ≃L[ℂ] (J → ℂ))
    (h : ∀ a j, l a j = ∑ i, a i * eval x (pderiv i (f j))) :
    HasStrictFDerivAt (fun z : I → ℂ => fun j => eval z (f j))
      (l : (I → ℂ) →L[ℂ] (J → ℂ)) x := by
  have hl : fderiv ℂ (fun z : I → ℂ => fun j => eval z (f j)) x =
      (l : (I → ℂ) →L[ℂ] (J → ℂ)) := by
    apply ContinuousLinearMap.ext
    intro a
    funext j
    exact (jacobian_tuple f x a j).trans (h a j).symm
  rw [← hl]
  exact (analytic_tuple f x).hasStrictFDerivAt

end LeanK6.SphereSlice

/-! # Prime ideals and Euclidean closure for the zero locus of a saturation -/

namespace LeanK6.SphereResolution

open MvPolynomial

/-- A point of the saturation lies on the zero locus of a prime over `I` avoiding `t`. -/
theorem prime_locus {ι : Type} [Fintype ι] (I : Ideal (MvPolynomial ι ℂ))
    (t : MvPolynomial ι ℂ) (x : ι → ℂ) (hx : x ∈ zeroLocus ℂ (strictIdeal I t)) :
    ∃ P : Ideal (MvPolynomial ι ℂ),
      P.IsPrime ∧ I ≤ P ∧ t ∉ P ∧ x ∈ zeroLocus ℂ P := by
  have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime _
  -- Elements of S are products of a power of t and a polynomial nonzero at x.
  let S := Submonoid.powers t ⊔ (RingHom.ker (eval x)).primeCompl
  have hI : Disjoint (I : Set (MvPolynomial ι ℂ)) (S : Set _) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hs
    obtain ⟨u, hu, f, hf, rfl⟩ := Submonoid.mem_sup.mp hs
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    exact Ideal.mem_primeCompl_iff.mp hf
      (RingHom.mem_ker.mpr (hx f (strictIdeal_mem.mpr ⟨n, hp⟩)))
  obtain ⟨P, hP, hIP, hPS⟩ := I.exists_le_prime_disjoint S hI
  refine ⟨P, hP, hIP, ?_, ?_⟩
  · exact Set.disjoint_right.mp hPS (Submonoid.mem_sup_left (Submonoid.mem_powers t))
  · intro f hf
    change eval x f = 0
    by_contra h
    exact Set.disjoint_left.mp hPS hf
      (Submonoid.mem_sup_right (Ideal.mem_primeCompl_iff.mpr (mt RingHom.mem_ker.mp h)))

private theorem continuous_eval_at_points {ι : Type} (f : MvPolynomial ι ℂ) :
    Continuous (fun x : ι → ℂ => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact continuous_const
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul, eval_X]
    exact hf.mul (continuous_apply i)

/-- Equations in the saturation vanish on the Euclidean closure of the part of
`V(I)` where `t` is nonzero. -/
theorem strict_closed {ι : Type} [Fintype ι] (I : Ideal (MvPolynomial ι ℂ))
    (t : MvPolynomial ι ℂ) :
    closure (zeroLocus ℂ I ∩ {x | eval x t ≠ 0}) ⊆ zeroLocus ℂ (strictIdeal I t) := by
  intro x hx f hf
  obtain ⟨n, hn⟩ := strictIdeal_mem.mp hf
  have h : Set.EqOn (fun y => eval y f) (fun _ => (0 : ℂ))
      (zeroLocus ℂ I ∩ {y | eval y t ≠ 0}) := by
    intro y hy
    have he : eval y (t ^ n * f) = 0 := hy.1 _ hn
    rw [map_mul, map_pow] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero n hy.2)
  exact h.closure (continuous_eval_at_points f) continuous_const hx

end LeanK6.SphereResolution

/-!
# Complex points for finite projections

Approach a point along a line avoiding the zero set of a nonzero polynomial.
Separate one point from all other members of a finite set by a product of
coordinate differences.
-/

namespace LeanK6.SphereResolution

open Filter MvPolynomial
open scoped Topology

variable {ι : Type}

/-- There is a sequence tending to `y` on which `b` never vanishes, even if
`b` vanishes at `y`. -/
theorem avoiding_sequence [Fintype ι] (b : MvPolynomial ι ℂ) (hb : b ≠ 0) (y : ι → ℂ) :
    ∃ u : ℕ → ι → ℂ, Tendsto u atTop (𝓝 y) ∧ ∀ n, eval (u n) b ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℂ, eval x b ≠ 0 := by
    by_contra! h
    exact hb (MvPolynomial.funext fun x ↦ (h x).trans (map_zero (eval x)).symm)
  let L : ℂ → ι → ℂ := fun t i ↦ t * (x i - y i) + y i
  let A : ι → Polynomial ℂ :=
    fun i ↦ Polynomial.X * Polynomial.C (x i - y i) + Polynomial.C (y i)
  let p : Polynomial ℂ := eval₂Hom Polynomial.C A b
  have heval (t : ℂ) : p.eval t = eval (L t) b := by
    change Polynomial.evalRingHom t (eval₂Hom Polynomial.C A b) =
      eval₂Hom (RingHom.id ℂ) (L t) b
    rw [map_eval₂Hom]
    refine eval₂Hom_congr ?_ ?_ rfl
    · exact RingHom.ext fun _ ↦ Polynomial.eval_C
    · funext i
      simp [A, L]
  have hp : p ≠ 0 := by
    intro h
    have hL : L 1 = x := by funext i; simp [L]
    apply hx
    rw [← hL, ← heval, h, Polynomial.eval_zero]
  -- In a punctured neighbourhood of zero, the finitely many roots can be avoided.
  have havoid : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p.eval t ≠ 0 :=
    nhdsNE_le_cofinite _ (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite
  obtain ⟨t, ht, hnt⟩ := exists_seq_forall_of_frequently havoid.frequently
  have ht0 : Tendsto t atTop (𝓝 (0 : ℂ)) := ht.mono_right nhdsWithin_le_nhds
  refine ⟨fun n ↦ L (t n), tendsto_pi_nhds.mpr ?_, fun n ↦ ?_⟩
  · intro i
    simpa only [L, zero_mul, zero_add] using (ht0.mul_const (x i - y i)).add_const (y i)
  · rw [← heval]
    exact hnt n

/-- A polynomial whose value at `x` distinguishes it from every other point
of a finite set. The set need not contain `x`. -/
theorem separates_finite [Fintype ι] (S : Set (ι → ℂ)) (hs : S.Finite) (x : ι → ℂ) :
    ∃ f : MvPolynomial ι ℂ, ∀ v ∈ S, eval v f = eval x f → v = x := by
  classical
  let T := S \ {x}
  let : Fintype T := (show T.Finite from hs.sdiff).fintype
  have hd (v : T) : ∃ i, x i ≠ v.val i :=
    Function.ne_iff.mp (Ne.symm (show v.val ≠ x from v.property.2))
  choose k hk using hd
  let f : MvPolynomial ι ℂ := ∏ v : T, (X (k v) - C (v.val (k v)))
  have hfx : eval x f ≠ 0 := by
    unfold f
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    rw [map_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hk v)
  refine ⟨f, ?_⟩
  intro v hv heq
  by_contra hvx
  let a : T := ⟨v, hv, hvx⟩
  apply hfx
  rw [← heq]
  unfold f
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [a]

end LeanK6.SphereResolution

noncomputable section
namespace LeanK6.SphereResolution
open Filter Topology MvPolynomial
open scoped Classical
set_option maxHeartbeats 680000
set_option linter.unusedSectionVars false
namespace Lifted

variable {ι : Type} {d : ℕ}

private theorem continuous_eval (f : MvPolynomial ι ℂ) :
    Continuous (fun x : ι → ℂ => eval x f) := by
  simp only [MvPolynomial.eval_eq]
  fun_prop

private theorem simultaneous (P : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun a : (Fin d → ℂ) × ℂ => (spec P a.1).eval a.2) := by
  simp only [spec, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_eval (P.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

theorem root_limit {P : Polynomial (MvPolynomial (Fin d) ℂ)}
    {x : ℂ} {xs : ℕ → ℂ} {y : Fin d → ℂ} {ys : ℕ → Fin d → ℂ}
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (root : ∀n, (spec P (ys n)).IsRoot (xs n)) : (spec P y).IsRoot x := by
  have h := ((simultaneous P).tendsto (y,x)).comp (hy.prodMk_nhds hx)
  change Tendsto (fun n => (spec P (ys n)).eval (xs n)) atTop (𝓝 ((spec P y).eval x)) at h
  have z : (fun n => (spec P (ys n)).eval (xs n)) = fun _ => 0 :=
    funext fun n => root n
  rw [z] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem box_approach [Fintype ι]
    (separate : ∀ S : Set (ι → ℂ), S.Finite → ∀x : ι → ℂ, ∃f : MvPolynomial ι ℂ,
      ∀v∈S, eval v f = eval x f → v=x)
    (P : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (mono : ∀i, (P i).Monic)
    {y : Fin d → ℂ} {ys : ℕ → Fin d → ℂ} (hy : Tendsto ys atTop (𝓝 y))
    (x : ι → ℂ) (S : Set (ι → ℂ))
    (tracked : ∀ f : MvPolynomial ι ℂ, ∃ vs : ℕ → ι → ℂ, (∀ n, vs n ∈ S) ∧
      (∀ n i, (spec (P i) (ys n)).IsRoot (vs n i)) ∧
      Tendsto (fun n => eval (vs n) f) atTop (𝓝 (eval x f))) :
    x ∈ closure S := by
  let W := fun i => {z : ℂ | (spec (P i) y).IsRoot z}
  obtain ⟨f,sep⟩ := separate {v | ∀i, v i ∈ W i}
    (Set.Finite.pi' fun i => finite_spec_isRoot (mono i) y) x
  obtain ⟨v,vs,roots,vl⟩ := tracked f
  have bd (i:ι) : Bornology.IsBounded (Set.range (fun n => v n i)) :=
    spec_root_sequence_bounded (mono i) hy fun n => roots n i
  choose R rr using fun i => (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp (bd i)
  have cp := isCompact_univ_pi (fun i => isCompact_closedBall (0:ℂ) (R i))
  obtain ⟨w,_,a,am,aw⟩ := cp.tendsto_subseq (x:=v) fun n i _ => rr i ⟨n,rfl⟩
  have ww : ∀ i, w i ∈ W i := fun i => root_limit
    (tendsto_pi_nhds.mp aw i) (hy.comp am.tendsto_atTop) fun n => roots (a n) i
  have fw : eval w f = eval x f := tendsto_nhds_unique
    (((continuous_eval f).tendsto w).comp aw) (vl.comp am.tendsto_atTop)
  rw [← sep w ww fw]
  exact mem_closure_of_tendsto aw (Eventually.of_forall fun n => vs (a n))

section Algebraic
variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
  (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) (inj : Function.Injective φ)
  (fin : φ.toRingHom.IsIntegral)

include inj fin in
theorem root_cone (a : A) :
    ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
    ∀ (y : Fin d → ℂ) (z : ℂ), (spec P y).IsRoot z ↔
       ∃ψ : A →ₐ[ℂ] ℂ, ψ.comp φ = aeval y ∧ ψ a=z := by
  let : Algebra (MvPolynomial (Fin d) ℂ) A := φ.toRingHom.toAlgebra
  obtain ⟨P,m,h,r⟩ := finite_projection φ inj fin a
  refine ⟨P,m,fun y z => ⟨r y z,?_⟩⟩
  rintro ⟨ψ,e,rfl⟩
  have hp := congrArg ψ h
  rw [map_zero, Polynomial.aeval_def] at hp
  change ψ.toRingHom (Polynomial.eval₂ φ.toRingHom a P) = 0 at hp
  rw [Polynomial.hom_eval₂, show ψ.toRingHom.comp φ.toRingHom = (aeval y).toRingHom from
    congrArg AlgHom.toRingHom e] at hp
  rw [Polynomial.IsRoot.def, spec, Polynomial.eval_map]
  exact hp

end Algebraic

end Lifted
end LeanK6.SphereResolution
end

noncomputable section
namespace LeanK6.SphereResolution
open Filter Topology MvPolynomial
open scoped Classical
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

namespace Lifted
variable {ι : Type} [Fintype ι]
variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
  (π : MvPolynomial ι ℂ →ₐ[ℂ] A)

def point (ψ : A →ₐ[ℂ] ℂ) (i : ι) : ℂ := ψ (π (X i))

theorem point_eval (ψ : A →ₐ[ℂ] ℂ) (f : MvPolynomial ι ℂ) :
    eval (point π ψ) f = ψ (π f) := by
  exact (DFunLike.congr_fun (aeval_unique (ψ.comp π)) f).symm

theorem projected (x : A →ₐ[ℂ] ℂ) (t : A) (ht : t≠0) [Algebra.FiniteType ℂ A] :
    point π x ∈ closure {v : ι → ℂ | ∃ ψ : A →ₐ[ℂ] ℂ, ψ t≠0 ∧ v = point π ψ} := by
  obtain ⟨d,φ,inj,fin⟩ := exists_integral_inj_algHom_of_fg ℂ A
  obtain ⟨b,bne,dvb⟩ := nonzero_base_multiple φ fin t ht
  let y : Fin d → ℂ := (x.comp φ) ∘ X
  have origin : x.comp φ = aeval y := aeval_unique _
  obtain ⟨ys,cy,off⟩ := avoiding_sequence b bne y
  have h (n:ℕ) (ψ : A →ₐ[ℂ] ℂ) (a : ψ.comp φ = aeval (ys n)) : ψ t ≠ 0 := by
    intro z
    have van : ψ (φ b) = 0 := by
      obtain ⟨u,eu⟩ := dvb
      rw [eu, map_mul,z,zero_mul]
    apply off n
    exact (DFunLike.congr_fun a b).symm.trans van
  choose P mono roots using fun i => root_cone φ inj fin (π (X i))
  apply box_approach separates_finite P mono cy
  intro f
  obtain ⟨R,m,r⟩ := root_cone φ inj fin (π f)
  obtain ⟨zs,rz,sz⟩ := spec_root_tracking m cy
    ((r y (x (π f))).mpr ⟨x,origin,rfl⟩)
  choose ψ lift pf using fun n => (r (ys n) (zs n)).mp (rz n)
  refine ⟨fun n => point π (ψ n), fun n => ⟨ψ n,h n (ψ n) (lift n),rfl⟩,?_,?_⟩
  · exact fun n i => (roots i _ _).mpr ⟨ψ n, lift n, rfl⟩
  · have eq : (fun n => eval (point π (ψ n)) f) = zs := funext fun n =>
      (point_eval π (ψ n) f).trans (pf n)
    rw [eq,point_eval]
    exact sz

theorem prime_approach (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
    (t : MvPolynomial ι ℂ) (ht : t ∉ J) (x : ι → ℂ) (hx : x ∈ zeroLocus ℂ J) :
    x ∈ closure (zeroLocus ℂ J ∩ {z | eval z t ≠ 0}) := by
  let A := MvPolynomial ι ℂ ⧸ J
  let π : MvPolynomial ι ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ J
  let ψ : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J (aeval x) (mem_zeroLocus_iff.mp hx)
  have nz : π t ≠ 0 := fun e => ht (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have origin : point π ψ = x := funext fun i => aeval_X x i
  have h := projected π ψ (π t) nz
  rw [origin] at h
  refine closure_mono ?_ h
  rintro _ ⟨χ,off,rfl⟩
  refine ⟨mem_zeroLocus_iff.mpr fun f hf => ?_,?_⟩
  · have e : π f=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    change eval _ f = 0
    rw [point_eval, e, map_zero]
  · change eval _ t ≠ 0
    rwa [point_eval]

end Lifted

variable {ι : Type} [Fintype ι]

theorem strict_dense (I : Ideal (MvPolynomial ι ℂ)) (t : MvPolynomial ι ℂ) :
    zeroLocus ℂ (strictIdeal I t) ⊆ closure (zeroLocus ℂ I ∩ {x | eval x t ≠ 0}) := by
  intro x hx
  obtain ⟨J,hj,ij,z,q⟩ := prime_locus I t x hx
  exact closure_mono (Set.inter_subset_inter_left _ (zeroLocus_anti_mono ij))
    (Lifted.prime_approach J t z x q)

theorem strict_exact (I : Ideal (MvPolynomial ι ℂ)) (t : MvPolynomial ι ℂ) :
    closure (zeroLocus ℂ I ∩ {x | eval x t ≠ 0}) = zeroLocus ℂ (strictIdeal I t) :=
  Set.Subset.antisymm (strict_closed I t) (strict_dense I t)

end LeanK6.SphereResolution
end
