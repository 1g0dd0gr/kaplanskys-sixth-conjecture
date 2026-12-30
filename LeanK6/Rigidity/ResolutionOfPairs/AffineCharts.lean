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

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Generic and closed points in an affine chart of a projective image

For a family of regular functions on an integral affine variety, the ideal of the
normalized image in the chart `i` can be computed at the generic point.  This
also applies if some members of the family are identically zero, provided the
chosen denominator is nonzero.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {k A K I : Type} [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]

def normalized (f : I → A) (i : I) (q : A →ₐ[k] K) (l : I) : K :=
  q (f l) / q (f i)

def chartIdeal (k : Type) [Field k] [Algebra k A] (f : I → A) (i : I) :
    Ideal (MvPolynomial I k) :=
  vanishingIdeal k {z | ∃ χ : A →ₐ[k] k, χ (f i) ≠ 0 ∧ z = normalized f i χ}

theorem chartIdeal_eq_top_of_eq_zero (f : I → A) {i : I} (hi : f i = 0) :
    chartIdeal k f i = ⊤ := by
  apply top_unique
  rintro p _ z ⟨χ, hχ, _⟩
  exact (hχ (hi ▸ map_zero χ)).elim

/-- A single numerator and exponent work for every choice of the field-valued point. -/
theorem exists_numerator (f : I → A) (i : I) (P : MvPolynomial I k) :
    ∃ (n : ℕ) (a : A), ∀ {L : Type} [Field L] [Algebra k L] (q : A →ₐ[k] L),
      q (f i) ≠ 0 → aeval (normalized f i q) P * q (f i) ^ n = q a := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, algebraMap k A c, ?_⟩
    intro L _ _ q _
    rw [aeval_C, pow_zero, mul_one, q.commutes]
  | add P Q hP hQ =>
    obtain ⟨n, a, ha⟩ := hP
    obtain ⟨m, b, hb⟩ := hQ
    refine ⟨n + m, a * (f i) ^ m + b * (f i) ^ n, ?_⟩
    intro L _ _ q hq
    rw [map_add, add_mul, pow_add, map_add, map_mul, map_pow, map_mul, map_pow,
      ← ha q hq, ← hb q hq]
    ac_rfl
  | mul_X P l hP =>
    obtain ⟨n, a, ha⟩ := hP
    refine ⟨n+1, a * f l, ?_⟩
    intro L _ _ q hq
    rw [map_mul, aeval_X, pow_succ, mul_mul_mul_comm, normalized, div_mul_cancel₀ _ hq,
      ha q hq, map_mul]

section ClosedPoints

variable [IsAlgClosed k] [Algebra.FiniteType k A]

theorem exists_character (k : Type) [Field k] [IsAlgClosed k]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ χ : A →ₐ[k] k, ∀ a, χ a = 0 ↔ a ∈ m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let φ : A ⧸ m →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k m), fun a => ?_⟩
  change φ (Ideal.Quotient.mk m a) = 0 ↔ _
  rw [map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem eq_zero_of_characters [IsDomain A] {a : A} (h : ∀ χ : A →ₐ[k] k, χ a = 0) :
    a = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  apply Ideal.mem_bot.mp
  rw [← IsJacobsonRing.out (R := A) inferInstance ((Ideal.isPrime_bot (α := A)).isRadical)]
  apply Ideal.mem_sInf.mpr
  rintro m ⟨_, hm⟩
  obtain ⟨χ, hχ⟩ := exists_character k m
  exact (hχ a).mp (h χ)

theorem span_eq_top_iff (f : I → A) :
    Ideal.span (Set.range f) = ⊤ ↔ ∀ χ : A →ₐ[k] k, ∃ i, χ (f i) ≠ 0 := by
  constructor
  · intro h χ
    by_contra! hχ
    have hker : Ideal.span (Set.range f) ≤ RingHom.ker χ.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hχ i
    have : χ 1 = 0 := hker (by rw [h]; exact Submodule.mem_top)
    exact one_ne_zero ((map_one χ).symm.trans this)
  · intro h
    by_contra h'
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h'
    obtain ⟨χ, hχ⟩ := exists_character k m
    obtain ⟨i, hi⟩ := h χ
    exact hi ((hχ _).mpr (hle (Ideal.subset_span ⟨i, rfl⟩)))

theorem chartIdeal_eq_ker [IsDomain A] (f : I → A) (i : I)
    (q : A →ₐ[k] K) (hq : Function.Injective q) (hi : q (f i) ≠ 0) :
    chartIdeal k f i = RingHom.ker (aeval (R := k) (normalized f i q)).toRingHom := by
  ext P
  obtain ⟨n, a, ha⟩ := exists_numerator f i P
  change P ∈ chartIdeal k f i ↔ aeval (normalized f i q) P = 0
  rw [← mul_eq_zero_iff_right (pow_ne_zero n hi), ha q hi, map_eq_zero_iff q hq]
  constructor
  · intro h
    have hprod : a * f i = 0 := by
      apply eq_zero_of_characters (k := k)
      intro χ
      rw [map_mul]
      by_cases hχ : χ (f i) = 0
      · exact mul_eq_zero_of_right _ hχ
      rw [← ha χ hχ, h _ ⟨χ, hχ, rfl⟩, zero_mul, zero_mul]
    exact (mul_eq_zero.mp hprod).resolve_right (fun e => hi (e ▸ map_zero q))
  · rintro rfl _ ⟨χ, hχ, rfl⟩
    apply (mul_eq_zero_iff_right (pow_ne_zero n hχ)).mp
    rw [ha χ hχ, map_zero]

end ClosedPoints

end ResolutionCharts
end

/-!
# Identifying the original affine coordinate ring inside a function field

The chart in which the distinguished coordinate is one has the same image
in the function field as the affine coordinate ring. We record the compatible
ring isomorphism, including compatibility with the two embeddings.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {k K A R I : Type} [Field k] [Field K] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k K]

theorem equiv_of_equal_range (e : R →+* K) (q : A →+* K)
    (he : Function.Injective e) (hq : Function.Injective q) (h : e.range = q.range) :
    ∃ φ : R ≃+* A, ∀ r, q (φ r) = e r := by
  let u := RingEquiv.ofLeftInverse (f := e) (Function.leftInverse_invFun he)
  let v := RingEquiv.ofLeftInverse (f := q) (Function.leftInverse_invFun hq)
  let w := RingEquiv.subringCongr h
  refine ⟨(u.trans w).trans v.symm, fun r => ?_⟩
  exact congrArg Subtype.val (v.apply_symm_apply (w (u r)))

theorem equiv_of_generators (e : R →+* K) (q : A →ₐ[k] K)
    (he : Function.Injective e) (hq : Function.Injective q)
    (f : I → A) (hgen : Algebra.adjoin k (Set.range f) = ⊤)
    (hcoord : ∀ i, ∃ r, e r = q (f i)) (hcoeff : ∀ a : k, ∃ r, e r = algebraMap k K a)
    (hpoly : ∀ r, ∃ p : MvPolynomial I k, e r = aeval (fun i => q (f i)) p) :
    ∃ φ : R ≃+* A, ∀ r, q (φ r) = e r := by
  apply equiv_of_equal_range e q.toRingHom he hq
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, hp⟩ := hpoly r
    exact ⟨aeval f p, (comp_aeval_apply f q p).trans hp.symm⟩
  · rintro ⟨a, rfl⟩
    change q a ∈ e.range
    have ha : a ∈ Algebra.adjoin k (Set.range f) := by rw [hgen]; exact Set.mem_univ _
    induction ha using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hcoord i
    | algebraMap a =>
      rw [q.commutes]
      exact hcoeff a
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end ResolutionCharts
end

/-!
# Coordinates in the Segre embedding

Inside a chart of the product the products of normalized coordinates generate
both families of normalized coordinates, by fixing one factor at its pivot.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {k K A I B : Type} [Field k] [Field K] [CommRing A]
    [Algebra k A] [Algebra k K]

def productFamily (f : I → A) (g : B → A) (z : I × B) : A :=
  f z.1 * g z.2

def productEval (q : A →ₐ[k] K) (f : I → A) (g : B → A) (i : I) (j : B) :
    MvPolynomial (I × B) k →+* K :=
  (aeval (normalized (productFamily f g) (i,j) q)).toRingHom

namespace Product

variable (q : A →ₐ[k] K) (f : I → A) (g : B → A)
    (i : I) (j : B)

theorem eval_X (l : I) (b : B) :
    productEval q f g i j (X (l,b)) = normalized f i q l * normalized g j q b := by
  change aeval _ (X (l,b) : MvPolynomial (I × B) k) = _
  rw [aeval_X, normalized, productFamily, productFamily, map_mul, map_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem eval_C (c : k) :
    productEval q f g i j (C c) = algebraMap k K c :=
  aeval_C _ _

theorem eval_first (hj : q (g j) ≠ 0) (l : I) :
    productEval q f g i j (X (l,j)) = normalized f i q l := by
  rw [eval_X, show normalized g j q j = 1 from div_self hj, mul_one]

theorem eval_second (hi : q (f i) ≠ 0) (b : B) :
    productEval q f g i j (X (i,b)) = normalized g j q b := by
  rw [eval_X, show normalized f i q i = 1 from div_self hi, one_mul]

theorem eval_range_le (S : Subring K)
    (hcoeff : ∀ c : k, algebraMap k K c ∈ S)
    (hf : ∀ l, normalized f i q l ∈ S)
    (hg : ∀ b, normalized g j q b ∈ S) :
    (productEval q f g i j).range ≤ S := by
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval_C]; exact hcoeff c
  | add _ _ h h' => rw [map_add]; exact add_mem h h'
  | mul_X _ z h =>
    obtain ⟨l,b⟩ := z
    rw [map_mul, eval_X]
    exact mul_mem h (mul_mem (hf l) (hg b))

theorem eval_poly_mem (hj : q (g j) ≠ 0) (p : MvPolynomial I k) :
    aeval (normalized f i q) p ∈ (productEval q f g i j).range := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, (eval_C q f g i j c).trans (aeval_C _ _).symm⟩
  | add _ _ h h' => rw [map_add]; exact add_mem h h'
  | mul_X _ l h =>
    rw [map_mul, aeval_X]
    exact mul_mem h ⟨X (l,j), eval_first q f g i j hj l⟩

section Scaled

variable {R : Type} [CommRing R] (e : R →+* K) (b : B → R)
    (d : ℕ) (scale : ∀ l, q (f i) ^ d * e (b l) = q (g l))

include scale in
theorem ratio_scaled (hi : q (f i) ≠ 0) (l : B) :
    e (b l) / e (b j) = normalized g j q l := by
  rw [normalized, ← scale, ← scale, mul_div_mul_left _ _ (pow_ne_zero d hi)]

include scale in
theorem eval_ideal_mem (hi : q (f i) ≠ 0) (hj : q (g j) ≠ 0)
    (hpoly : ∀ r, ∃ p : MvPolynomial I k, e r = aeval (normalized f i q) p)
    (x : R) (hx : x ∈ Ideal.span (Set.range b)) :
    e x / e (b j) ∈ (productEval q f g i j).range := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [ratio_scaled q f g i j e b d scale hi]
    exact ⟨X (i,l), eval_second q f g i j hi l⟩
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    obtain ⟨p, hp⟩ := hpoly r
    rw [smul_eq_mul, map_mul, mul_div_assoc, hp]
    exact mul_mem (eval_poly_mem q f g i j hj p) hx

end Scaled

end Product

end ResolutionCharts
end

/-!
# Simultaneous generators on the standard affine opens

Let the rings of the standard affine opens embed in a common function field.
An ideal sheaf on the projective variety restricts to a finite ideal on each
of those opens. The compatibility condition below is obtained by restricting
a generator to a principal overlap and clearing its denominator. Finiteness
then allows one degree and one family of sections for all the charts.
-/

noncomputable section

namespace ResolutionCharts

section Generators

variable {I K : Type} [Field K] {R : I → Type} [∀ i, CommRing (R i)]

theorem simultaneous_generators [Finite I]
    (e : ∀ i, R i →+* K) (he : ∀ i, Function.Injective (e i))
    (x : I → K) (hx : ∀ i, x i ≠ 0)
    (ratio : ∀ i j, ∃ t, e j t = x i / x j)
    (J : ∀ i, Ideal (R i)) (finite : ∀ i, (J i).FG)
    (overlap : ∀ i j a, a ∈ J i → ∃ n : ℕ, ∃ b ∈ J j, e j b = (x i / x j)^n * e i a) :
    ∃ (d n : ℕ) (b : ∀ i, Fin n → R i),
      (∀ i, Ideal.span (Set.range (b i)) = J i) ∧
      ∀ i j l, x i ^ d * e i (b i l) = x j ^ d * e j (b j l) := by
  classical
  have hgen : ∀ i, ∃ (n : ℕ) (a : Fin n → R i), Ideal.span (Set.range a) = J i :=
    fun i => Submodule.fg_iff_exists_fin_generating_family.mp (finite i)
  choose n a ha using hgen
  let T := Σ i, Fin (n i)
  have hmem (s : T) : a s.1 s.2 ∈ J s.1 :=
    (ha s.1) ▸ (Ideal.subset_span (Set.mem_range_self s.2))
  have hdeg (u : I × T) := overlap u.2.1 u.1 _ (hmem u.2)
  choose N hN using hdeg
  obtain ⟨d, hd⟩ := (Set.finite_range N).bddAbove
  have hmul (j : I) (s : T) : ∃ b ∈ J j, e j b = (x s.1 / x j)^d * e s.1 (a s.1 s.2) := by
    obtain ⟨b, hb, hb'⟩ := hN (j, s)
    obtain ⟨t, ht⟩ := ratio s.1 j
    have hle : N (j, s) ≤ d := hd (Set.mem_range_self (j, s))
    refine ⟨t ^ (d - N (j, s)) * b, (J j).mul_mem_left _ hb, ?_⟩
    rw [map_mul, map_pow, ht, hb']
    change (x s.1 / x j) ^ (d - N (j, s)) * ((x s.1 / x j) ^ N (j, s) * _) = _
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  choose b hb hb' using hmul
  let := Fintype.ofFinite T
  let r := (Fintype.equivFin T).symm
  refine ⟨d, Fintype.card T, fun i l => b i (r l), ?_, ?_⟩
  · intro i
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact hb i (r l)
    · rw [← ha i]
      apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      apply Ideal.subset_span
      refine ⟨r.symm ⟨i, l⟩, ?_⟩
      dsimp only
      rw [r.apply_symm_apply]
      apply he i
      rw [hb']
      change (x i / x i)^d * e i (a i l) = _
      rw [div_self (hx i), one_pow, one_mul]
  · have key (j : I) (s : T) :
        x j ^ d * e j (b j s) = x s.1 ^ d * e s.1 (a s.1 s.2) := by
      rw [hb', ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (hx j)]
    exact fun i j l => (key i (r l)).trans (key j (r l)).symm

end Generators

end ResolutionCharts
end

/-!
# The affine algebra of a blowup chart

The algebra `R[J/a]` is the subalgebra of `R[1/a]` generated by `x/a` with
`x ∈ J`. It is the coordinate algebra of the affine blowup chart.
Evaluation at the generic point identifies this subalgebra with the ring
generated by the Segre coordinates.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {k K A R I B : Type} [Field k] [Field K] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k K]

/-- The explicit subalgebra `R[J/a]` of the localization. -/
abbrev centerChart (J : Ideal R) (a : R) : Subalgebra R (Localization.Away a) :=
  Algebra.adjoin R ((fun x => Localization.mk x ⟨a, Submonoid.mem_powers a⟩) '' (J : Set R))

section Embedding

variable (J : Ideal R) (e : R →+* K) {a : R} (ha : e a ≠ 0)

def evalLocalization : Localization.Away a →+* K :=
  IsLocalization.Away.lift a ha.isUnit

theorem evalLocalization_injective (he : Function.Injective e) :
    Function.Injective (evalLocalization e ha) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers a) _).mpr
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  rw [evalLocalization, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  exact congrArg _ (he h)

theorem evalLocalization_mk (r : R) :
    evalLocalization e ha (Localization.mk r ⟨a, Submonoid.mem_powers a⟩) = e r / e a := by
  rw [eq_div_iff ha, Localization.mk_eq_mk']
  have hL (x) : evalLocalization e ha (algebraMap R (Localization.Away a) x) = e x :=
    IsLocalization.Away.lift_eq _ _ _
  rw [← hL a, ← map_mul, IsLocalization.mk'_spec, hL]

def evalCenterChart : centerChart J a →+* K :=
  (evalLocalization e ha).comp (centerChart J a).val.toRingHom

theorem evalCenterChart_injective (he : Function.Injective e) :
    Function.Injective (evalCenterChart J e ha) :=
  fun _ _ h => Subtype.ext (evalLocalization_injective e ha he h)

theorem evalCenterChart_algebraMap (r : R) :
    evalCenterChart J e ha (algebraMap R (centerChart J a) r) = e r :=
  by
    change evalLocalization e ha (algebraMap R (Localization.Away a) r) = e r
    exact IsLocalization.Away.lift_eq (S := Localization.Away a) a ha.isUnit r

theorem evalCenterChart_mem (r : R) : e r ∈ (evalCenterChart J e ha).range :=
  ⟨algebraMap R (centerChart J a) r, evalCenterChart_algebraMap J e ha r⟩

theorem evalCenterChart_div_mem {r : R} (hr : r ∈ J) :
    e r / e a ∈ (evalCenterChart J e ha).range :=
  by
    let t : Localization.Away a := Localization.mk r ⟨a, Submonoid.mem_powers a⟩
    have ht : t ∈ centerChart J a := Algebra.subset_adjoin ⟨r, hr, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    exact evalLocalization_mk e ha r

end Embedding

section Segre

variable (q : A →ₐ[k] K) (f : I → A) (g : B → A)
    (i : I) (j : B) (e : R →+* K)
    (J : Ideal R) (b : B → R)

theorem chart_range_eq
    (hi : q (f i) ≠ 0) (hj : q (g j) ≠ 0)
    (hcoord : ∀ l, ∃ r, e r = normalized f i q l)
    (hcoeff : ∀ c : k, ∃ r, e r = algebraMap k K c)
    (hpoly : ∀ r, ∃ p : MvPolynomial I k, e r = aeval (normalized f i q) p)
    (hJ : Ideal.span (Set.range b) = J)
    (d : ℕ) (scale : ∀ l, q (f i) ^ d * e (b l) = q (g l))
    (ha : e (b j) ≠ 0) :
    (productEval q f g i j).range = (evalCenterChart J e ha).range := by
  apply le_antisymm
  · refine Product.eval_range_le _ _ _ _ _ _ ?_ ?_ ?_
    · intro c
      obtain ⟨r,hr⟩ := hcoeff c
      rw [← hr]
      exact evalCenterChart_mem J e ha r
    · intro l
      obtain ⟨r,hr⟩ := hcoord l
      rw [← hr]
      exact evalCenterChart_mem J e ha r
    · intro l
      rw [← Product.ratio_scaled q f g i j e b d scale hi]
      apply evalCenterChart_div_mem
      rw [← hJ]
      exact Ideal.subset_span (Set.mem_range_self _)
  · rintro _ ⟨⟨z,hz⟩, rfl⟩
    change evalLocalization e ha z ∈ (productEval q f g i j).range
    induction hz using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨r,hr,rfl⟩ := hx
      rw [evalLocalization_mk]
      apply Product.eval_ideal_mem q f g i j e b d scale hi hj hpoly
      rw [hJ]
      exact hr
    | algebraMap r =>
      obtain ⟨p,hp⟩ := hpoly r
      rw [evalLocalization, IsLocalization.Away.lift_eq, hp]
      exact Product.eval_poly_mem q f g i j hj p
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end Segre

end ResolutionCharts
end

/-!
# The polynomial presentation of each blowup chart

For the simultaneous generators of a center, a chart of the blowup has
exactly the ideal of the Segre image as its ideal of relations. The
coordinate of the distinguished row cuts out the inverse image of the
complement of the affine variety.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

section Factorization

variable {M T K : Type} [CommRing M] [CommRing T] [CommRing K]

theorem exists_surjection_of_equal_range (s : M →+* K) (e : T →+* K)
    (he : Function.Injective e) (h : s.range = e.range) :
    ∃ φ : M →+* T, Function.Surjective φ ∧ ∀ p, e (φ p) = s p := by
  let u := RingEquiv.subringCongr h
  let v := RingEquiv.ofLeftInverse (f := e) (Function.leftInverse_invFun he)
  refine ⟨v.symm.toRingHom.comp (u.toRingHom.comp s.rangeRestrict),
    v.symm.surjective.comp (u.surjective.comp s.rangeRestrict_surjective), fun p => ?_⟩
  exact congrArg Subtype.val (v.apply_symm_apply (u (s.rangeRestrict p)))

end Factorization

variable {k K A R I B : Type} [Field k] [Field K] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k K] [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

theorem centerChart_presentation
    (q : A →ₐ[k] K) (hq : Function.Injective q)
    (f : I → A) (g : B → A) (i : I) (j : B)
    (hi : q (f i) ≠ 0) (hj : q (g j) ≠ 0)
    (e : R →+* K) (he : Function.Injective e)
    (hcoord : ∀ l, ∃ r, e r = normalized f i q l)
    (hcoeff : ∀ c : k, ∃ r, e r = algebraMap k K c)
    (hpoly : ∀ r, ∃ p : MvPolynomial I k, e r = aeval (normalized f i q) p)
    (J : Ideal R) (b : B → R) (hJ : Ideal.span (Set.range b) = J)
    (d : ℕ) (scale : ∀ l, q (f i) ^ d * e (b l) = q (g l)) :
    ∃ φ : MvPolynomial (I × B) k →+* centerChart J (b j),
      Function.Surjective φ ∧
      RingHom.ker φ = chartIdeal k (productFamily f g) (i,j) ∧
      (∀ l (r : R), e r = normalized f i q l →
        φ (X (l,j)) = algebraMap R (centerChart J (b j)) r) ∧
      ∀ (c : k) (r : R), e r = algebraMap k K c →
        φ (C c) = algebraMap R (centerChart J (b j)) r := by
  have ha : e (b j) ≠ 0 := by
    intro h
    exact hj (by rw [← scale, h, mul_zero])
  have hden : q (productFamily f g (i,j)) ≠ 0 := by
    rw [productFamily, map_mul]
    exact mul_ne_zero hi hj
  have hinj := evalCenterChart_injective J e ha he
  obtain ⟨φ,hφ,hφe⟩ := exists_surjection_of_equal_range (productEval q f g i j)
    (evalCenterChart J e ha) hinj
    (chart_range_eq q f g i j e J b hi hj hcoord hcoeff hpoly hJ d scale ha)
  refine ⟨φ,hφ,?_,?_,?_⟩
  · rw [chartIdeal_eq_ker _ _ q hq hden]
    change RingHom.ker φ = RingHom.ker (productEval q f g i j)
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← hφe, map_eq_zero_iff _ hinj]
  · intro l r hr
    apply hinj
    rw [hφe, Product.eval_first q f g i j hj, evalCenterChart_algebraMap, hr]
  · intro c r hr
    apply hinj
    rw [hφe, Product.eval_C, evalCenterChart_algebraMap, hr]

end ResolutionCharts
end

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {k K A I B : Type} [Field k] [Field K] [CommRing A] [Algebra k A] [Algebra k K]

theorem pivot_ne (q : A →ₐ[k] K) (hq : Function.Injective q)
    (f : I → A) (g : B → A) (i : I) (j : B)
    (x : I × B → k) (hx : x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j))) :
    q (f i) ≠ 0 ∧ q (g j) ≠ 0 := by
  have h : q (productFamily f g (i,j)) ≠ 0 := by
    intro he
    have hz := (map_eq_zero_iff q hq).mp he
    rw [chartIdeal_eq_top_of_eq_zero _ hz] at hx
    have h1 := hx 1 (Submodule.mem_top)
    exact one_ne_zero ((map_one _).symm.trans h1)
  rwa [productFamily, map_mul, mul_ne_zero_iff] at h

end ResolutionCharts
end

/-!
# The affine part of the Segre image

The distinguished row of a normalized Segre chart recovers the original
affine algebra. Its nonvanishing locus consists exactly of the normalized
values of the given characters. This also describes the set whose Euclidean
closure is taken in the complex projective model.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial

variable {I B k A : Type} [Field k] [CommRing A] [Algebra k A]

def recover (o : I) (j : B) (x : I × B → k) (l : I) := x (l,j) / x (o,j)

theorem recover_numerator (o : I) (j : B) (p : MvPolynomial I k) :
    ∃ (n : ℕ) (P : MvPolynomial (I × B) k), ∀ x : I × B → k, x (o,j) ≠ 0 →
      eval x P = eval (recover o j x) p * x (o,j) ^ n := by
  obtain ⟨n,P,hP⟩ := exists_numerator (k := k)
    (fun i => (X (i,j) : MvPolynomial (I × B) k)) o p
  refine ⟨n,P,fun x hx => ?_⟩
  have h := hP (aeval (R := k) x) (by rw [aeval_X]; exact hx)
  have he : normalized (fun i => (X (i,j) : MvPolynomial (I × B) k)) o
      (aeval (R := k) x) = recover o j x := by
    funext l
    rw [normalized, aeval_X, aeval_X]
    rfl
  rw [he, aeval_X] at h
  exact h.symm

variable (f : I → A) (g : B → A) (o i : I) (j : B)

theorem recover_normalized (ho : f o = 1) (χ : A →ₐ[k] k)
    (h : χ (productFamily f g (i,j)) ≠ 0) :
    let y := normalized (productFamily f g) (i,j) χ
    y (o,j) ≠ 0 ∧ recover o j y = fun l => χ (f l) := by
  dsimp only
  have h' : χ (f i) ≠ 0 ∧ χ (g j) ≠ 0 := by
    rwa [productFamily, map_mul, mul_ne_zero_iff] at h
  have he (l : I) : normalized (productFamily f g) (i,j) χ (l,j) =
      χ (f l) / χ (f i) := by
    rw [normalized, productFamily, productFamily, map_mul, map_mul]
    exact mul_div_mul_right _ _ h'.2
  constructor
  · rw [he, ho, map_one]
    exact div_ne_zero one_ne_zero h'.1
  · funext l
    rw [recover, he, he, ho, map_one, div_div_div_cancel_right₀ h'.1, div_one]

theorem recover_relation (ho : f o = 1) (x : I × B → k)
    (hx : x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j))) (hxo : x (o,j) ≠ 0)
    (p q : MvPolynomial I k) (c : MvPolynomial (I × B) k)
    (h : ∀ χ : A →ₐ[k] k, χ (productFamily f g (i,j)) ≠ 0 →
      χ (aeval f p) = eval (normalized (productFamily f g) (i,j) χ) c * χ (aeval f q)) :
    eval (recover o j x) p = eval x c * eval (recover o j x) q := by
  obtain ⟨n,P,hP⟩ := recover_numerator o j p
  obtain ⟨m,Q,hQ⟩ := recover_numerator o j q
  let R := P * (X (o,j)) ^ m - c * Q * (X (o,j)) ^ n
  have hR (y : I × B → k) (hy : y (o,j) ≠ 0) :
      eval y R = (eval (recover o j y) p - eval y c * eval (recover o j y) q) *
        y (o,j) ^ (n + m) := by
    simp only [R, map_sub, map_mul, map_pow, eval_X, hP y hy, hQ y hy, pow_add, sub_mul]
    congr 1 <;> ac_rfl
  have hmem : R ∈ chartIdeal k (productFamily f g) (i,j) := by
    rintro _ ⟨χ,hχ,rfl⟩
    obtain ⟨hden,he⟩ := recover_normalized f g o i j ho χ hχ
    rw [aeval_eq_eval, hR _ hden, he]
    have h' := h χ hχ
    rw [comp_aeval_apply, comp_aeval_apply, aeval_eq_eval] at h'
    rw [h', sub_self, zero_mul]
  have hzero : eval x R = 0 := hx R hmem
  rw [hR _ hxo, mul_eq_zero_iff_right (pow_ne_zero _ hxo)] at hzero
  exact sub_eq_zero.mp hzero

theorem chartIdeal_cancel_power (ho : f o = 1) {n : ℕ} {p : MvPolynomial (I × B) k}
    (hp : X (o,j) ^ n * p ∈ chartIdeal k (productFamily f g) (i,j)) :
    p ∈ chartIdeal k (productFamily f g) (i,j) := by
  rintro _ ⟨χ,hχ,rfl⟩
  have ht := (recover_normalized f g o i j ho χ hχ).1
  have hm := hp _ ⟨χ,hχ,rfl⟩
  rw [map_mul, map_pow, aeval_X, mul_eq_zero_iff_left (pow_ne_zero n ht)] at hm
  exact hm

theorem chart_interior [IsAlgClosed k] [Algebra.FiniteType k A]
    (ho : f o = 1) (hf : Algebra.adjoin k (Set.range f) = ⊤)
    (hg : Ideal.span (Set.range g) = ⊤) :
    zeroLocus k (chartIdeal k (productFamily f g) (i,j)) ∩ {x | x (o,j) ≠ 0} =
      {x | ∃ χ : A →ₐ[k] k, χ (productFamily f g (i,j)) ≠ 0 ∧
        x = normalized (productFamily f g) (i,j) χ} := by
  ext x
  constructor
  · rintro ⟨hx,hxo⟩
    have hs : Function.Surjective (aeval (R := k) f) := by
      intro b
      change b ∈ (aeval (R := k) f).range
      rw [aeval_range, hf]
      exact Set.mem_univ _
    let e := aeval (R := k) (recover o j x)
    have he : RingHom.ker (aeval (R := k) f).toRingHom ≤ RingHom.ker e.toRingHom := by
      intro p hp
      have hz : aeval f p = 0 := hp
      have hr := recover_relation f g o i j ho x hx hxo p 0 0
        (fun χ _ => by rw [hz, map_zero, map_zero, zero_mul])
      rw [map_zero, zero_mul] at hr
      exact hr
    let χ := AlgHom.liftOfSurjective _ hs e he
    have hcoord (d : I × B) :
        χ (productFamily f g d) = x d * χ (productFamily f g (i,j)) := by
      obtain ⟨p,hp⟩ := hs (productFamily f g d)
      obtain ⟨q,hq⟩ := hs (productFamily f g (i,j))
      dsimp only [χ]
      rw [← hp, ← hq, AlgHom.liftOfSurjective_apply,
        AlgHom.liftOfSurjective_apply]
      have hr := recover_relation f g o i j ho x hx hxo p q (X d) (fun ψ hψ => by
        rw [hp, hq, eval_X, normalized, div_mul_cancel₀ _ hψ])
      rw [eval_X] at hr
      exact hr
    have hχ : χ (productFamily f g (i,j)) ≠ 0 := by
      intro hh
      obtain ⟨l,hl⟩ := (span_eq_top_iff (k := k) g).mp hg χ
      apply hl
      have h := hcoord (o,l)
      rwa [hh, mul_zero, productFamily, ho, one_mul] at h
    exact ⟨χ,hχ,funext fun d => (eq_div_iff hχ).mpr (hcoord d).symm⟩
  · rintro ⟨χ,hχ,rfl⟩
    exact ⟨fun _ hp => hp _ ⟨χ,hχ,rfl⟩, (recover_normalized f g o i j ho χ hχ).1⟩

end ResolutionCharts
end

/-!
# Integrality from smoothness and connectedness of the complex points

A ring which is a domain locally at every maximal ideal has idempotent
annihilator ideals. In the Noetherian case these are generated by
idempotent elements. Connectedness of the character space rules out
nontrivial idempotents.
-/

noncomputable section
namespace ResolutionCharts

variable {A : Type} [CommRing A]

theorem annihilator_idempotent
    (hloc : ∀ m : Ideal A, [m.IsMaximal] → IsDomain (Localization.AtPrime m))
    (a : A) : IsIdempotentElem ((⊥ : Ideal A).colon {a}) := by
  let I := (⊥ : Ideal A).colon {a}
  have mem (b : A) : b ∈ I ↔ b * a = 0 := Submodule.mem_colon_singleton
  change I * I = I
  refine le_antisymm Ideal.mul_le_left ?_
  intro b hb
  by_contra h
  let J := (I * I).colon {b}
  have memJ (s : A) : s ∈ J ↔ s * b ∈ I * I := Submodule.mem_colon_singleton
  have hJ : J ≠ ⊤ := fun ht => h (by simpa using (memJ 1).mp (ht.symm ▸ Submodule.mem_top))
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hJ
  have := hloc m
  let T := Localization.AtPrime m
  let q := algebraMap A T
  have ha : q a ≠ 0 := by
    intro hz
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl T a).mp hz
    exact s.2 (hle ((memJ s).mpr (Ideal.mul_mem_mul ((mem s).mpr hs) hb)))
  have hz : q b = 0 := by
    apply (mul_eq_zero_iff_right ha).mp
    rw [← map_mul, (mem b).mp hb, map_zero]
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl T b).mp hz
  exact s.2 (hle ((memJ s).mpr (by rw [hs]; exact zero_mem _)))

variable {k X : Type} [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A]
    [TopologicalSpace k] [T2Space k] [TopologicalSpace X] [ConnectedSpace X]
    (ρ : X → (A →ₐ[k] k)) (hρ : Function.Surjective ρ)
    (hc : ∀ a, Continuous (fun x => ρ x a))

omit [TopologicalSpace k] [T2Space k] [TopologicalSpace X] [ConnectedSpace X] in
include hρ in
theorem isUnit_of_forall_ne_zero (a : A) (ha : ∀ x, ρ x a ≠ 0) : IsUnit a := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨χ,hχ⟩ := exists_character k m
  obtain ⟨x,rfl⟩ := hρ χ
  exact ha x ((hχ a).mpr (hle (Ideal.subset_span (Set.mem_singleton a))))

include hρ hc in
theorem idempotent_of_connected (a : A) (ha : IsIdempotentElem a) :
    a = 0 ∨ a = 1 := by
  have he : a * a = a := ha
  have hz : (1-a) * a = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have heq : {x | ρ x a ≠ 0} = {x | ρ x (1-a) = 0} := by
    ext x
    change ρ x a ≠ 0 ↔ ρ x (1-a) = 0
    constructor
    · intro h
      apply (mul_eq_zero_iff_right h).mp
      rw [← map_mul, hz, map_zero]
    · intro h h'
      rw [map_sub, map_one, h', sub_zero] at h
      exact one_ne_zero h
  have hcl : IsClopen {x | ρ x a ≠ 0} :=
    ⟨by rw [heq]; exact isClosed_eq (hc _) continuous_const, isOpen_ne_fun (hc a) continuous_const⟩
  rcases isClopen_iff.mp hcl with hempty | hall
  · left
    have hu : IsUnit (1-a) := by
      apply isUnit_of_forall_ne_zero ρ hρ
      intro x h
      have hx : x ∈ {x | ρ x (1-a) = 0} := h
      rw [← heq, hempty] at hx
      exact hx
    exact hu.mul_right_eq_zero.mp hz
  · right
    have hu : IsUnit a := isUnit_of_forall_ne_zero ρ hρ a fun x => by
      change x ∈ {x | ρ x a ≠ 0}
      rw [hall]
      trivial
    exact hu.mul_left_cancel (he.trans (mul_one _).symm)

include hρ hc in
theorem domain_of_connected [IsNoetherianRing A]
    (hloc : ∀ m : Ideal A, [m.IsMaximal] → IsDomain (Localization.AtPrime m)) :
    IsDomain A := by
  have : Nontrivial A := (ρ (Classical.arbitrary X)).toRingHom.domain_nontrivial
  have : NoZeroDivisors A := by
    constructor
    intro b a h
    let I := (⊥ : Ideal A).colon {a}
    have mem (s : A) : s ∈ I ↔ s * a = 0 := Submodule.mem_colon_singleton
    obtain ⟨e,he,hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I
      (Ideal.fg_of_isNoetherianRing I)).mp (annihilator_idempotent hloc a)
    change I = Ideal.span {e} at hI
    rcases idempotent_of_connected ρ hρ hc e he with rfl | rfl
    · left
      have hb := (mem b).mpr h
      rw [hI, Ideal.span_singleton_zero] at hb
      exact hb
    · right
      have h1 : (1 : A) ∈ I := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa using (mem 1).mp h1
  exact NoZeroDivisors.to_isDomain A

end ResolutionCharts
end
