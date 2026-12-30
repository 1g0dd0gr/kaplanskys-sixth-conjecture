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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialOrbit
public import LeanK6.Rigidity.Cohomology.Sphere.MonicGerm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Orbit coefficients and meromorphy on a lifted arc (§4.6)

The full product over the permutation subgroup keeps multiplicities, even at
points with stabilizers. Its coefficients descend to the diagonal quotient.
Only the restrictions of these functions to the downstairs arc are required
to be meromorphic. The lift and its analyticity are used off the centre.
-/

noncomputable section

open Filter Polynomial
open scoped Classical Topology

namespace LeanK6.OrbitCoefficientGerms

open LeanK6.PeriodMaps.Sphere.Geo
open Endpoint Special

variable {J : Type} [Fintype J] [DecidableEq J]
    (P : Subgroup (Equiv.Perm J)) {F : Type} [TopologicalSpace F]
    (A : Action P F) (f : F → ℂ)

/-- The coordinate polynomial upstairs, indexed by all group elements. -/
def orbitPolynomial (x : F) : Polynomial ℂ :=
  ∏ g : P, (X - C (f (A.move g x)))

/-- For the endpoint convention, moving the base point by `g` reindexes the
factors by left multiplication by `g`. -/
theorem orbitPolynomial_move (g : P) (x : F) :
    orbitPolynomial P A f (A.move g x) = orbitPolynomial P A f x := by
  unfold orbitPolynomial
  simp_rw [← A.mul]
  exact Equiv.prod_comp (Equiv.mulLeft g) (fun h : P ↦ X - C (f (A.move h x)))

theorem monic_orbitPolynomial (x : F) : (orbitPolynomial P A f x).Monic :=
  monic_prod_X_sub_C (fun g : P ↦ f (A.move g x)) Finset.univ

theorem natDegree_orbitPolynomial (x : F) :
    (orbitPolynomial P A f x).natDegree = Fintype.card P :=
  (natDegree_finsetProd_X_sub_C_eq_card Finset.univ
    (fun g : P ↦ f (A.move g x))).trans Finset.card_univ

/-- The lower coefficients on the sphere quotient. The SL component drops out before
taking coefficients. -/
def orbitCoeff (i : Fin (Fintype.card P)) : (sphereAction P A).Space → ℂ :=
  Quotient.lift (fun z : F × SL J ↦ (orbitPolynomial P A f z.1).coeff i.val) (by
    rintro z _ ⟨g, rfl⟩
    change _ = (orbitPolynomial P A f (A.move g z.1)).coeff i.val
    rw [orbitPolynomial_move])

@[simp] theorem orbitCoeff_project (i : Fin (Fintype.card P)) (x : F) (y : SL J) :
    orbitCoeff P A f i ((sphereAction P A).project (x, y)) =
      (orbitPolynomial P A f x).coeff i.val := rfl

/-- Form the polynomial over the ring of continuous functions, then specialize
its coefficients by evaluation at each point. -/
theorem continuous_orbitPolynomial_coeff (hf : Continuous f) (n : ℕ) :
    Continuous (fun x ↦ (orbitPolynomial P A f x).coeff n) := by
  let a (g : P) : C(F, ℂ) := ⟨fun x ↦ f (A.move g x), hf.comp (A.move g).continuous⟩
  let p : Polynomial C(F, ℂ) := ∏ g : P, (X - C (a g))
  suffices (fun x ↦ (orbitPolynomial P A f x).coeff n) = ⇑(p.coeff n) by
    rw [this]
    exact (p.coeff n).continuous
  funext x
  let e : C(F, ℂ) →+* ℂ :=
    (Pi.evalRingHom (fun _ : F ↦ ℂ) x).comp ContinuousMap.coeFnRingHom
  have he : p.map e = orbitPolynomial P A f x := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rfl
  rw [← he, coeff_map]
  rfl

theorem continuous_orbitCoeff (hf : Continuous f) (i : Fin (Fintype.card P)) :
    Continuous (orbitCoeff P A f i) := by
  have hq : Topology.IsQuotientMap (sphereAction P A).project := isQuotientMap_quotient_mk'
  exact hq.continuous_iff.mpr
    ((continuous_orbitPolynomial_coeff P A f hf i.val).comp continuous_fst)

/-- The whole polynomial is recovered from the lower coefficients and the
fixed leading term. -/
theorem orbitPolynomial_eq (x : F) (y : SL J) :
    orbitPolynomial P A f x = X ^ Fintype.card P +
      ∑ i : Fin (Fintype.card P),
        C (orbitCoeff P A f i ((sphereAction P A).project (x, y))) * X ^ i.val := by
  have h := (monic_orbitPolynomial P A f x).as_sum
  rw [natDegree_orbitPolynomial, ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- The identity factor makes `f x` a root for every choice of SL coordinate. -/
theorem orbit_relation (x : F) (y : SL J) :
    (f x) ^ Fintype.card P +
      (∑ i : Fin (Fintype.card P),
        orbitCoeff P A f i ((sphereAction P A).project (x, y)) * (f x) ^ i.val) = 0 := by
  have h : (orbitPolynomial P A f x).eval (f x) = 0 := by
    simp only [orbitPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : P)) (by rw [A.one, sub_self])
  rw [orbitPolynomial_eq P A f x y] at h
  simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using h

/-- A positive power map preserves the punctured germ of the Laurent
factorization, including when its analytic factor vanishes identically. -/
theorem meromorphicAt_comp_pow {a : ℂ → ℂ} (ha : MeromorphicAt a 0)
    {N : ℕ} (hN : 0 < N) : MeromorphicAt (fun t : ℂ ↦ a (t ^ N)) 0 := by
  obtain ⟨m, u, hu, he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp ha
  have hp : AnalyticAt ℂ (fun t : ℂ ↦ t ^ N) 0 := analyticAt_id.fun_pow N
  have h0 : (0 : ℂ) ^ N = 0 := zero_pow hN.ne'
  have hc : AnalyticAt ℂ (fun t : ℂ => u (t ^ N)) 0 := hu.comp_of_eq hp h0
  refine ((hp.meromorphicAt.fun_zpow m).fun_smul hc.meromorphicAt).congr ?_
  have ht : Tendsto (fun t : ℂ ↦ t ^ N) (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hp.continuousAt.tendsto
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [(ht.eventually he).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht' ht₀
  simpa only [sub_zero] using (ht' (pow_ne_zero N (show t ≠ 0 from ht₀))).symm

/-- Meromorphy of a coordinate along any punctured lift of the ramified arc.
No extension of the lift or compatibility of its values at zero is needed. -/
theorem meromorphicAt_of_punctured_lift
    (q : ℂ → (sphereAction P A).Space) (x : ℂ → F) (y : ℂ → SL J)
    {N : ℕ} (hN : 0 < N)
    (hlift : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (sphereAction P A).project (x t, y t) = q (t ^ N))
    (hb : ∀ i, MeromorphicAt (orbitCoeff P A f i ∘ q) 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (fun z ↦ f (x z)) t) :
    MeromorphicAt (fun t ↦ f (x t)) 0 := by
  refine MonicPolynomialGerms.meromorphicAt_of_monic (Fintype.card_pos (α := P))
    (a := fun i t ↦ orbitCoeff P A f i (q (t ^ N)))
    (fun i ↦ meromorphicAt_comp_pow (hb i) hN) hx ?_
  filter_upwards [hlift] with t ht
  rw [← ht]
  exact orbit_relation P A f (x t) (y t)

end LeanK6.OrbitCoefficientGerms

end
