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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.MvPolynomial.Tower

public section

/-!
# Reduction of the ground field (Section 2)

In a product of matrix algebras, multiplication and the unit have fixed
zero-one coefficients. We write the nine sets of equations for a Hopf
structure with these coefficients, form their ideal over the algebraic
closure of the rationals, and apply the Nullstellensatz. The simple left
ideals given by columns recover the block dimensions over each field.

The main result `LeanK6.GroundField.groundFieldReduction` reduces the
divisibility theorem to its statement over the algebraic closure of ℚ.
-/

noncomputable section
namespace LeanK6.GroundField

open MvPolynomial

/-- Structure constants for the fixed algebra. Natural number coefficients
suffice in the matrix-unit basis. -/
structure Table (ι : Type*) where
  unitCoeff : ι → ℕ
  mulCoeff : ι → ι → ι → ℕ

/-- The variables are the coefficients of Δ, ε and S, in that order. -/
abbrev Slot (ι : Type*) := (ι × ι × ι) ⊕ (ι ⊕ (ι × ι))

section Tables

variable {ι R : Type*}

@[expose] def comul (x : Slot ι → R) (i a b : ι) : R := x (.inl (i, a, b))
@[expose] def counit (x : Slot ι → R) (i : ι) : R := x (.inr (.inl i))
@[expose] def antipode (x : Slot ι → R) (i a : ι) : R := x (.inr (.inr (i, a)))

variable [Fintype ι] [DecidableEq ι]

/-- Nine families of equalities. Parameterizing their relation allows use
with both equality in a field and equality after polynomial evaluation.
Input indices precede output indices. -/
@[expose] def checks [CommRing R] (t : Table ι) (x : Slot ι → R)
    (E : R → R → Prop) : Prop :=
  -- Δ(1) = 1 ⊗ 1
  (∀ a b, E (∑ i, (t.unitCoeff i : R) * comul x i a b)
    ((t.unitCoeff a : R) * (t.unitCoeff b : R))) ∧
  -- Δ(i j) = Δ(i) Δ(j)
  (∀ i j a b, E (∑ k, (t.mulCoeff i j k : R) * comul x k a b)
    (∑ u, ∑ v, ∑ w, ∑ z,
      comul x i u v * comul x j w z * (t.mulCoeff u w a : R) * (t.mulCoeff v z b : R))) ∧
  -- ε(1) = 1 and ε(i j) = ε(i) ε(j)
  E (∑ i, (t.unitCoeff i : R) * counit x i) 1 ∧
  (∀ i j, E (∑ k, (t.mulCoeff i j k : R) * counit x k) (counit x i * counit x j)) ∧
  -- (Δ ⊗ id) Δ = (id ⊗ Δ) Δ
  (∀ i a b c, E (∑ u, comul x i u c * comul x u a b)
    (∑ v, comul x i a v * comul x v b c)) ∧
  -- (ε ⊗ id) Δ = id = (id ⊗ ε) Δ
  (∀ i a, E (∑ u, comul x i u a * counit x u) ((if i = a then 1 else 0 : ℕ) : R)) ∧
  (∀ i a, E (∑ v, comul x i a v * counit x v) ((if i = a then 1 else 0 : ℕ) : R)) ∧
  -- μ(S ⊗ id) Δ = η ε = μ(id ⊗ S) Δ
  (∀ i a, E (∑ u, ∑ v, ∑ w, comul x i u v * antipode x u w * (t.mulCoeff w v a : R))
    (counit x i * (t.unitCoeff a : R))) ∧
  (∀ i a, E (∑ u, ∑ v, ∑ w, comul x i u v * antipode x v w * (t.mulCoeff u w a : R))
    (counit x i * (t.unitCoeff a : R)))

abbrev Valid [CommRing R] (t : Table ι) (x : Slot ι → R) : Prop :=
  checks t x Eq

private theorem checks_mono [CommRing R] (t : Table ι) (x : Slot ι → R)
    {E G : R → R → Prop} (h : ∀ p q, E p q → G p q) :
    checks t x E → checks t x G := by
  rintro ⟨a, b, c, d, e, f, g, i, j⟩
  exact ⟨fun v w => h _ _ (a v w), fun u v w z => h _ _ (b u v w z),
    h _ _ c, fun u v => h _ _ (d u v), fun u v w z => h _ _ (e u v w z),
    fun u v => h _ _ (f u v), fun u v => h _ _ (g u v),
    fun u v => h _ _ (i u v), fun u v => h _ _ (j u v)⟩

/-- Evaluating the universal equations gives the coefficient identities. -/
private theorem checks_aeval (F : Type*) [Field F] [Field R] [Algebra F R]
    (t : Table ι) (x : Slot ι → R) :
    checks t (X : Slot ι → MvPolynomial (Slot ι) F)
      (fun p q => aeval x p = aeval x q) ↔ Valid t x := by
  simp only [Valid, checks, comul, counit, antipode, map_sum, map_mul,
    map_natCast, map_one, aeval_X]

/-- The set of left sides minus right sides in the nine equation families.
We specify it as the least set containing each indicated difference. -/
@[expose] def equationSet [CommRing R] (t : Table ι) (x : Slot ι → R) : Set R :=
  {p | ∀ S : Set R, checks t x (fun f g => f - g ∈ S) → p ∈ S}

private theorem checks_equationSet [CommRing R] (t : Table ι) (x : Slot ι → R) :
    checks t x (fun f g => f - g ∈ equationSet t x) :=
  ⟨fun a b _ h => h.1 a b,
   fun i j a b _ h => h.2.1 i j a b,
   fun _ h => h.2.2.1,
   fun i j _ h => h.2.2.2.1 i j,
   fun i a b c _ h => h.2.2.2.2.1 i a b c,
   fun i a _ h => h.2.2.2.2.2.1 i a,
   fun i a _ h => h.2.2.2.2.2.2.1 i a,
   fun i a _ h => h.2.2.2.2.2.2.2.1 i a,
   fun i a _ h => h.2.2.2.2.2.2.2.2 i a⟩

theorem equationSet_subset_iff [CommRing R] (t : Table ι) (x : Slot ι → R) (S : Set R) :
    equationSet t x ⊆ S ↔ checks t x (fun f g => f - g ∈ S) :=
  ⟨fun h => checks_mono t x (fun _ _ hm => h hm) (checks_equationSet t x),
   fun h _ hm => hm S h⟩

/-- Over the field L, take the ideal generated by the rational polynomials
expressing the bialgebra axioms and the two antipode identities. -/
@[expose] def hopfIdeal (L : Type*) [Field L] [Algebra ℚ L] (t : Table ι) :
    Ideal (MvPolynomial (Slot ι) L) :=
  Ideal.span (MvPolynomial.map (algebraMap ℚ L) '' equationSet t X)

/-- A point over an extension K of L is a common zero of the generated
ideal precisely when its coefficients satisfy the Hopf equations. -/
theorem mem_zeroLocus_hopfIdeal_iff (L : Type*) [Field L] [Algebra ℚ L]
    {K : Type*} [Field K] [Algebra L K] (t : Table ι) (x : Slot ι → K) :
    x ∈ zeroLocus K (hopfIdeal L t) ↔ Valid t x := by
  let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  let : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq' rfl
  rw [hopfIdeal, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image, aeval_map_algebraMap]
  change equationSet t (X : Slot ι → MvPolynomial (Slot ι) ℚ) ⊆
    {p | aeval x p = 0} ↔ Valid t x
  rw [equationSet_subset_iff]
  simp only [Set.mem_ofPred_eq, map_sub, sub_eq_zero]
  exact checks_aeval ℚ t x

/-- The given structure over K witnesses that the ideal over L is proper. -/
theorem hopfIdeal_ne_top (L : Type*) [Field L] [Algebra ℚ L]
    {K : Type*} [Field K] [Algebra L K] (t : Table ι) (x : Slot ι → K)
    (hx : Valid t x) : hopfIdeal L t ≠ ⊤ := by
  have hz := (mem_zeroLocus_hopfIdeal_iff L t x).mpr hx
  intro h
  rw [h, zeroLocus_top] at hz
  exact hz

/-- Apply the weak Nullstellensatz to the ideal of Hopf equations.
The algebra table is unchanged. -/
theorem descendTable (L : Type*) [Field L] [Algebra ℚ L] [IsAlgClosed L]
    {K : Type*} [Field K] [Algebra L K] (t : Table ι) (x : Slot ι → K)
    (hx : Valid t x) : ∃ y : Slot ι → L, Valid t y := by
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ (hopfIdeal_ne_top L t x hx)
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hm
  rw [hy] at hle
  refine ⟨y, (mem_zeroLocus_hopfIdeal_iff L t y).mp ?_⟩
  exact fun p hp => (mem_vanishingIdeal_singleton_iff y p).mp (hle hp)

/-- Extension and restriction of coefficients along a fixed field embedding
preserve all nine equation families. -/
theorem valid_map_iff {K L : Type*} [Field K] [Field L] {t : Table ι} {x : Slot ι → K}
    (f : K →+* L) : Valid t (f ∘ x) ↔ Valid t x := by
  unfold Valid checks comul counit antipode
  simp only [Function.comp_apply, ← map_natCast f, ← map_mul, ← map_sum,
    ← map_one f, f.injective.eq_iff]

theorem Valid.map {K L : Type*} [Field K] [Field L] {t : Table ι} {x : Slot ι → K}
    (hx : Valid t x) (f : K →+* L) : Valid t (f ∘ x) :=
  (valid_map_iff f).mpr hx

/-- Choose a single embedding of the algebraic closure of ℚ into L. -/
def algebraicEmbedding (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] :
    AlgebraicClosure ℚ →+* L :=
  let : Algebra ℚ L := (Rat.castHom L).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] L).toRingHom

/-- Matrix units indexed by block, row and column. -/
abbrev BlockIx {n : ℕ} (d : Fin n → ℕ) :=
  Σ i : Fin n, Fin (d i) × Fin (d i)

/-- In the matrix-unit basis a nonzero product occurs precisely at
E(i,r,s) E(i,s,t) = E(i,r,t). The unit has one in all diagonal positions. -/
@[expose] def matrixTable {n : ℕ} (d : Fin n → ℕ) : Table (BlockIx d) where
  unitCoeff a := if a.2.1 = a.2.2 then 1 else 0
  mulCoeff a b c :=
    if a.1 = b.1 ∧ b.1 = c.1 ∧ a.2.2.val = b.2.1.val ∧
        a.2.1.val = c.2.1.val ∧ b.2.2.val = c.2.2.val then 1 else 0

theorem card_blockIx {n : ℕ} (d : Fin n → ℕ) :
    Fintype.card (BlockIx d) = ∑ i, (d i)^2 := by
  simp [BlockIx, Fintype.card_sigma, Fintype.card_prod, pow_two]

@[expose] def HasSplitTable (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ x : Slot (BlockIx d) → K, Valid (matrixTable d) x

/-- The arithmetic target depends only on the same list d of block sizes. -/
@[expose] def SplitDegreeBound (K : Type*) [Field K] : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
    HasSplitTable K d → ∀ i, d i ∣ ∑ j, (d j)^2

end Tables

section SplitAlgebra

variable {F H : Type*} [Field F] [Ring H] [Algebra F H]
variable {n : ℕ} {d : Fin n → ℕ}

abbrev SplitAlg (F : Type*) {n : ℕ} (d : Fin n → ℕ) :=
  (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) F

/-- The dimension of the algebra is the sum of the squares of the block sizes. -/
theorem finrank_split (e : H ≃ₐ[F] SplitAlg F d) :
    Module.finrank F H = ∑ i, (d i)^2 := by
  rw [e.toLinearEquiv.finrank_eq]
  simp [SplitAlg, Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

private def oneColumn {m : ℕ} (j : Fin m) :
    (Fin m → F) →ₗ[F] Matrix (Fin m) (Fin m) F where
  toFun u := Matrix.of fun a b => if b = j then u a else 0
  map_add' u v := by
    ext a b
    by_cases h : b = j <;> simp [h]
  map_smul' t u := by
    ext a b
    by_cases h : b = j <;> simp [h]

private theorem oneColumn_apply {m : ℕ} (j : Fin m) (u : Fin m → F) (a b : Fin m) :
    oneColumn j u a b = if b = j then u a else 0 := rfl

private theorem mul_oneColumn {m : ℕ} (j : Fin m) (u : Fin m → F)
    (A : Matrix (Fin m) (Fin m) F) :
    A * oneColumn j u = oneColumn j (A.mulVec u) := by
  ext a b
  by_cases h : b = j <;>
    simp [Matrix.mul_apply, oneColumn_apply, h, Matrix.mulVec, dotProduct]

private theorem sum_oneColumn {m : ℕ} :
    (∑ j : Fin m, oneColumn j (Pi.single j (1 : F))) = 1 := by
  ext a b
  simp only [Matrix.sum_apply, oneColumn_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.single_apply, Matrix.one_apply]

private def blockColumn (F : Type*) [Field F] {n : ℕ} (d : Fin n → ℕ)
    (i : Fin n) (j : Fin (d i)) : (Fin (d i) → F) →ₗ[F] SplitAlg F d :=
  (LinearMap.single F (fun k => Matrix (Fin (d k)) (Fin (d k)) F) i).comp (oneColumn j)

private theorem blockColumn_apply (i : Fin n) (j : Fin (d i)) (u : Fin (d i) → F)
    (a : Fin (d i)) : blockColumn F d i j u i a j = u a := by
  simp [blockColumn, oneColumn_apply]

private theorem mul_blockColumn (i : Fin n) (j : Fin (d i)) (u : Fin (d i) → F)
    (A : SplitAlg F d) :
    A * blockColumn F d i j u = blockColumn F d i j ((A i).mulVec u) := by
  simp only [blockColumn, LinearMap.comp_apply, LinearMap.single_apply,
    ← Pi.single_mul_right, mul_oneColumn]

private theorem sum_blockColumn :
    (∑ i : Fin n, ∑ j : Fin (d i), blockColumn F d i j (Pi.single j (1 : F))) = 1 := by
  unfold blockColumn
  simp only [LinearMap.comp_apply, ← map_sum, sum_oneColumn]
  exact LinearMap.sum_single_apply _ (1 : SplitAlg F d)

private theorem mulVec_reaches {m : ℕ} {u : Fin m → F} (hu : u ≠ 0) (v : Fin m → F) :
    ∃ A : Matrix (Fin m) (Fin m) F, A.mulVec u = v := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hu
  change u b ≠ 0 at hb
  refine ⟨Matrix.of (fun a c => if c = b then v a / u b else 0), ?_⟩
  funext a
  simp [Matrix.mulVec, dotProduct, ite_mul, div_mul_cancel₀ _ hb]

variable (e : H ≃ₐ[F] SplitAlg F d) (i : Fin n) (j : Fin (d i))

private def liftColumn : (Fin (d i) → F) →ₗ[F] H :=
  e.symm.toLinearMap.comp (blockColumn F d i j)

private theorem liftColumn_injective : Function.Injective (liftColumn e i j) := by
  intro u v h
  have eq : blockColumn F d i j u = blockColumn F d i j v := e.symm.injective h
  funext a
  simpa only [blockColumn_apply] using
    congrArg (fun m : SplitAlg F d => m i a j) eq

private theorem mul_liftColumn (u : Fin (d i) → F) (h : H) :
    h * liftColumn e i j u = liftColumn e i j ((e h i).mulVec u) := by
  apply e.injective
  simp [liftColumn, mul_blockColumn]

/-- The left ideal supported on a single column of a specified block. -/
def columnIdeal : Submodule H H where
  carrier := Set.range (liftColumn e i j)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, map_add _ _ _⟩
  smul_mem' := by
    rintro h _ ⟨u, rfl⟩
    exact ⟨(e h i).mulVec u, (mul_liftColumn e i j u h).symm⟩

private def columnEquiv : (Fin (d i) → F) ≃ₗ[F] columnIdeal e i j := by
  refine LinearEquiv.ofBijective
    ((liftColumn e i j).codRestrict ((columnIdeal e i j).restrictScalars F)
      (fun u => ⟨u, rfl⟩)) ⟨?_, ?_⟩
  · intro u v h
    exact liftColumn_injective e i j (congrArg Subtype.val h)
  · rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩

theorem finrank_columnIdeal : Module.finrank F (columnIdeal e i j) = d i := by
  rw [← (columnEquiv e i j).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem simple_columnIdeal : IsSimpleModule H (columnIdeal e i j) := by
  let : Nonempty (Fin (d i)) := ⟨j⟩
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨(columnEquiv e i j).injective.nontrivial, ?_⟩
  rintro ⟨_, u, rfl⟩ hx ⟨_, v, rfl⟩
  have hu : u ≠ 0 := by
    intro heq
    apply hx
    apply Subtype.ext
    exact heq ▸ (liftColumn e i j).map_zero
  obtain ⟨A, hA⟩ := mulVec_reaches hu v
  let a : SplitAlg F d := Pi.single i A
  refine ⟨e.symm a, Subtype.ext ?_⟩
  change e.symm a * liftColumn e i j u = liftColumn e i j v
  rw [mul_liftColumn, AlgEquiv.apply_symm_apply]
  simp [a, hA]

private theorem sum_columnLift (e0 : H ≃ₐ[F] SplitAlg F d) :
    (∑ k : Fin n, ∑ l : Fin (d k), liftColumn e0 k l (Pi.single l (1 : F))) = 1 := by
  simp only [liftColumn, LinearMap.comp_apply, ← map_sum, sum_blockColumn]
  exact e0.symm.map_one

/-- The regular module of a product of matrix algebras is the sum of its
simple column ideals. In particular the specialized algebra is semisimple. -/
theorem semisimple_of_split (e0 : H ≃ₐ[F] SplitAlg F d) : IsSemisimpleRing H := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  let T := sSup {I : Submodule H H | IsSimpleModule H I}
  have hunit : (1 : H) ∈ T := by
    rw [← sum_columnLift e0]
    refine T.sum_mem (fun k _ => T.sum_mem (fun l _ => ?_))
    have he : columnIdeal e0 k l ≤ T :=
      le_sSup (s := {I : Submodule H H | IsSimpleModule H I}) (simple_columnIdeal e0 k l)
    exact he (show liftColumn e0 k l _ ∈ columnIdeal e0 k l from ⟨_, rfl⟩)
  exact top_unique (fun x _ => by simpa only [smul_eq_mul, mul_one] using T.smul_mem x hunit)

variable (V : Type*) [AddCommGroup V] [Module H V] [Module F V] [IsScalarTower F H V]

include e in
/-- Every simple left module is generated by one column of some matrix
block. No independent finite-dimensionality assumption on V is needed. -/
theorem finrank_simple [IsSimpleModule H V] :
    ∃ k, Module.finrank F V = d k := by
  let := IsSimpleModule.nontrivial H V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f := LinearMap.toSpanSingleton H V v
  have hs : ∃ (k : Fin n) (l : Fin (d k)), f.domRestrict (columnIdeal e k l) ≠ 0 := by
    by_contra! h
    have hun := sum_columnLift e
    apply hv
    calc
      v = f 1 := (one_smul H v).symm
      _ = 0 := by
        rw [← hun, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        exact LinearMap.congr_fun (h k l)
          ⟨liftColumn e k l (Pi.single l (1 : F)), ⟨_, rfl⟩⟩
  obtain ⟨k, l, hkl⟩ := hs
  let := simple_columnIdeal e k l
  let iso := LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hkl)
  exact ⟨k, ((iso.restrictScalars F).finrank_eq).symm.trans (finrank_columnIdeal e k l)⟩

include e in
/-- A bound on the block sizes proves the bound for each simple module. -/
theorem degree_dvd_of_blocks [IsSimpleModule H V]
    (hb : ∀ k, d k ∣ ∑ l, (d l)^2) :
    Module.finrank F V ∣ Module.finrank F H := by
  obtain ⟨k, hk⟩ := finrank_simple e V
  rw [hk, finrank_split e]
  exact hb k

include e in
/-- Conversely, it suffices to use the divisibility statement on simple
left ideals to recover it for every block of positive size. -/
theorem blocks_dvd_of_leftIdeals (hd : ∀ k, NeZero (d k))
    (h : ∀ I : Submodule H H, IsSimpleModule H I →
      Module.finrank F I ∣ Module.finrank F H) : ∀ k, d k ∣ ∑ l, (d l)^2 := by
  intro k
  let := hd k
  have h0 := h _ (simple_columnIdeal e k 0)
  rwa [finrank_columnIdeal, finrank_split e] at h0

end SplitAlgebra

/-- Specialization to the algebraic closure of the rationals. -/
theorem descendToAlgebraicClosure {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} {d : Fin n → ℕ} (h : HasSplitTable K d) :
    HasSplitTable (AlgebraicClosure ℚ) d := by
  let : Algebra (AlgebraicClosure ℚ) K := (algebraicEmbedding K).toAlgebra
  obtain ⟨x, hx⟩ := h
  exact descendTable (AlgebraicClosure ℚ) (matrixTable d) x hx

/-- A structure table for the multiplication associated with each splitting suffices for
the changes of field and degree. -/
theorem reduceToAlgebraicClosure {K H V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Ring H] [Algebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V]
    (tableOfSplit : ∀ (n : ℕ) (d : Fin n → ℕ), (H ≃ₐ[K] SplitAlg K d) → HasSplitTable K d)
    (bound : SplitDegreeBound (AlgebraicClosure ℚ)) :
    Module.finrank K V ∣ Module.finrank K H := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K H
  exact degree_dvd_of_blocks e V (bound n d hd (descendToAlgebraicClosure (tableOfSplit n d e)))

open Module
open scoped TensorProduct
section Coordinates
variable {ι F H : Type*} [Field F] [Ring H] [Algebra F H]
variable (b : Basis ι F H) (t : Table ι)

/-- Structure constants for the fixed unit and multiplication of H. -/
@[expose] def Fits : Prop :=
  (∀ i, b.coord i 1 = (t.unitCoeff i : F)) ∧
  (∀ i j k, b.coord k (b i * b j) = (t.mulCoeff i j k : F))

variable {n : ℕ} {d : Fin n → ℕ}

private def readEntries (F : Type*) [Field F] {n : ℕ} (d : Fin n → ℕ) :
    SplitAlg F d ≃ₗ[F] (BlockIx d → F) where
  toFun h a := h a.1 a.2.1 a.2.2
  invFun u i := Matrix.of fun r s => u ⟨i, r, s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def splitBasis (e : H ≃ₐ[F] SplitAlg F d) : Basis (BlockIx d) F H :=
  Basis.ofEquivFun (e.toLinearEquiv.trans (readEntries F d))

private theorem entry (e : H ≃ₐ[F] SplitAlg F d) (x : H) (a : BlockIx d) :
    (splitBasis e).coord a x = e x a.1 a.2.1 a.2.2 :=
  Basis.ofEquivFun_repr_apply (e.toLinearEquiv.trans (readEntries F d)) x a

/-- The coefficient of a matrix unit is the corresponding matrix entry. -/
theorem splitBasis_repr (e : H ≃ₐ[F] SplitAlg F d) (x : H) (a : BlockIx d) :
    (splitBasis e).repr x a = e x a.1 a.2.1 a.2.2 := entry e x a

/-- Each basis vector reads as the indicated matrix unit under the splitting. -/
theorem readBasis (e : H ≃ₐ[F] SplitAlg F d) (x : BlockIx d)
    (i : Fin n) (r s : Fin (d i)) :
    e (splitBasis e x) i r s = if x = ⟨i, r, s⟩ then 1 else 0 := by
  exact (entry e _ ⟨i,r,s⟩).symm.trans ((splitBasis e).repr_self_apply _ _)

/-- The multiplication table in matrix-unit coordinates is exactly the
zero-one table used in specialization. -/
theorem split_fits (e : H ≃ₐ[F] SplitAlg F d) :
    Fits (splitBasis e) (matrixTable d) := by
  constructor
  · intro i
    rw [entry, map_one]
    simp [matrixTable, Matrix.one_apply]
  · rintro ⟨i, r, s⟩ ⟨j, u, v⟩ ⟨k, a, c⟩
    rw [entry, map_mul, Pi.mul_apply, Matrix.mul_apply]
    by_cases hj : j = k
    · subst j
      by_cases hi : i = k
      · subst i
        rw [Finset.sum_eq_single s]
        · simp [readBasis, matrixTable, ← Fin.ext_iff, mul_ite, ← ite_and, and_comm, and_left_comm, and_assoc, eq_comm]
        · intro z _ h
          simp [readBasis, Ne.symm h]
        · simp
      · simp [readBasis, matrixTable, hi]
    · simp [readBasis, matrixTable, hj]

variable (D : H →ₗ[F] H ⊗[F] H) (E : H →ₗ[F] F) (S : H →ₗ[F] H)

/-- Read the entries of three linear maps in a given basis. -/
@[expose] def coordinates : Slot ι → F
  | .inl (i, a, c) => (b.tensorProduct b).coord (a, c) (D (b i))
  | .inr (.inl i) => E (b i)
  | .inr (.inr (i, a)) => b.coord a (S (b i))

/-- The nine laws of a Hopf structure in Mathlib. -/
@[expose] def operatorLaws : Prop :=
  D 1 = 1 ∧
  (LinearMap.mul F H).compr₂ D = (LinearMap.mul F (H ⊗[F] H)).compl₁₂ D D ∧
  E 1 = 1 ∧
  (LinearMap.mul F H).compr₂ E = (LinearMap.mul F F).compl₁₂ E E ∧
  TensorProduct.assoc F H H H ∘ₗ D.rTensor H ∘ₗ D = D.lTensor H ∘ₗ D ∧
  E.rTensor H ∘ₗ D = TensorProduct.mk F _ _ 1 ∧
  E.lTensor H ∘ₗ D = (TensorProduct.mk F _ _).flip 1 ∧
  LinearMap.mul' F H ∘ₗ S.rTensor H ∘ₗ D = Algebra.linearMap F H ∘ₗ E ∧
  LinearMap.mul' F H ∘ₗ S.lTensor H ∘ₗ D = Algebra.linearMap F H ∘ₗ E

/-- This constructor keeps the algebra structure definitionally unchanged. -/
@[expose, instance_reducible] def hopfOfLaws (h : operatorLaws D E S) : HopfAlgebra F H where
  toAlgebra := inferInstance
  comul := D
  counit := E
  antipode := S
  comul_one := h.1
  mul_compr₂_comul := h.2.1
  counit_one := h.2.2.1
  mul_compr₂_counit := h.2.2.2.1
  coassoc := h.2.2.2.2.1
  rTensor_counit_comp_comul := h.2.2.2.2.2.1
  lTensor_counit_comp_comul := h.2.2.2.2.2.2.1
  mul_antipode_rTensor_comul := h.2.2.2.2.2.2.2.1
  mul_antipode_lTensor_comul := h.2.2.2.2.2.2.2.2

private theorem testMap {M : Type*} [AddCommMonoid M] [Module F M]
    {f g : H →ₗ[F] M} : f = g ↔ ∀ i, f (b i) = g (b i) :=
  ⟨fun h _ => by rw [h], b.ext⟩

private theorem testElt {x y : H} :
    x = y ↔ ∀ i, b.coord i x = b.coord i y := b.ext_elem_iff

private theorem testTensor {x y : H ⊗[F] H} :
    x = y ↔ ∀ i j, (b.tensorProduct b).coord (i,j) x = (b.tensorProduct b).coord (i,j) y := by
  rw [(b.tensorProduct b).ext_elem_iff, Prod.forall]
  exact Iff.rfl

private theorem testTriple {x y : H ⊗[F] (H ⊗[F] H)} :
    x = y ↔ ∀ i j k, (b.tensorProduct (b.tensorProduct b)).coord (i,j,k) x =
      (b.tensorProduct (b.tensorProduct b)).coord (i,j,k) y := by
  simp only [(b.tensorProduct (b.tensorProduct b)).ext_elem_iff, Prod.forall, Basis.coord_apply]

private theorem tensorCoeff (a c : ι) (x y : H) :
    (b.tensorProduct b).coord (a,c) (x ⊗ₜ[F] y) = b.coord a x * b.coord c y := by
  simp only [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

private theorem tripleCoeff (a c d : ι) (x : H) (y : H ⊗[F] H) :
    (b.tensorProduct (b.tensorProduct b)).coord (a,c,d) (x ⊗ₜ[F] y) =
      b.coord a x * (b.tensorProduct b).coord (c,d) y := by
  simp only [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

private theorem assocCoeff (a c d : ι) (x : H ⊗[F] H) (y : H) :
    (b.tensorProduct (b.tensorProduct b)).coord (a,c,d)
      (TensorProduct.assoc F H H H (x ⊗ₜ[F] y)) =
    (b.tensorProduct b).coord (a,c) x * b.coord d y := by
  induction x using TensorProduct.inductionOn with
  | tmul x z => rw [TensorProduct.assoc_tmul, tripleCoeff, tensorCoeff, tensorCoeff, mul_assoc]
  | add x z hx hz => rw [TensorProduct.add_tmul, map_add, map_add, hx, hz, map_add, add_mul]

variable [Fintype ι]

private theorem expand1 (x : H) : x = ∑ i, b.coord i x • b i :=
  (b.sum_repr x).symm

private theorem expand2 (x : H ⊗[F] H) :
    x = ∑ i, ∑ j, (b.tensorProduct b).coord (i,j) x • (b i ⊗ₜ[F] b j) := by
  simpa only [Fintype.sum_prod_type, Basis.tensorProduct_apply, Basis.coord_apply] using
    ((b.tensorProduct b).sum_repr x).symm

omit [Fintype ι] in
private theorem oneCoeff (hb : Fits b t) (a c : ι) :
    (b.tensorProduct b).coord (a,c) (1 : H ⊗[F] H) = (t.unitCoeff a : F) * (t.unitCoeff c : F) := by
  change (b.tensorProduct b).coord (a,c) (1 ⊗ₜ[F] 1) = _
  rw [tensorCoeff, hb.1, hb.1]

private theorem prodCoeff (hb : Fits b t) (a c : ι) (x y : H ⊗[F] H) :
    (b.tensorProduct b).coord (a,c) (x*y) =
    ∑ u, ∑ v, ∑ w, ∑ z, (b.tensorProduct b).coord (u,v) x *
      (b.tensorProduct b).coord (w,z) y * (t.mulCoeff u w a : F) * (t.mulCoeff v z c : F) := by
  conv_lhs => rw [expand2 b x, expand2 b y]
  simp only [Finset.sum_mul, smul_mul_assoc]
  simp only [Finset.mul_sum, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, smul_eq_mul, tensorCoeff, hb.2, mul_assoc]

private theorem leftProdCoeff (hb : Fits b t) (a v : ι) (x : H) :
    b.coord a (x * b v) = ∑ w, b.coord w x * (t.mulCoeff w v a : F) := by
  conv_lhs => rw [expand1 b x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hb.2]

private theorem rightProdCoeff (hb : Fits b t) (a u : ι) (x : H) :
    b.coord a (b u * x) = ∑ w, b.coord w x * (t.mulCoeff u w a : F) := by
  conv_lhs => rw [expand1 b x]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hb.2]

private theorem transformCoeff {M : Type*} [AddCommMonoid M] [Module F M]
    (f : H →ₗ[F] M) (p : M →ₗ[F] F) (x : H) :
    p (f x) = ∑ u, b.coord u x * p (f (b u)) := by
  conv_lhs => rw [expand1 b x]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem scalarCoeff (f : H →ₗ[F] F) (x : H) :
    f x = ∑ u, b.coord u x * f (b u) := by
  conv_lhs => rw [expand1 b x]
  simp only [map_sum, map_smul, smul_eq_mul]

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem vecCoeff (i a : ι) :
    b.coord a (b i) = if i = a then 1 else 0 := b.repr_self_apply i a

omit [Fintype ι] in
private theorem kronecker (i a : ι) :
    b.coord a (b i) = ((if i = a then 1 else 0 : ℕ) : F) := by
  simp only [vecCoeff, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

private theorem coassocLeftCoeff (a c d : ι) (x : H ⊗[F] H) :
    (b.tensorProduct (b.tensorProduct b)).coord (a,c,d)
      (TensorProduct.assoc F H H H (D.rTensor H x)) =
    ∑ u, (b.tensorProduct b).coord (u,d) x * (b.tensorProduct b).coord (a,c) (D (b u)) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.rTensor_tmul, assocCoeff, vecCoeff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem coassocRightCoeff (a c d : ι) (x : H ⊗[F] H) :
    (b.tensorProduct (b.tensorProduct b)).coord (a,c,d) (D.lTensor H x) =
    ∑ v, (b.tensorProduct b).coord (a,v) x * (b.tensorProduct b).coord (c,d) (D (b v)) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.lTensor_tmul, tripleCoeff, vecCoeff,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem counitLeftCoeff (a : ι) (x : H ⊗[F] H) :
    b.coord a (TensorProduct.lid F H (E.rTensor H x)) =
    ∑ u, (b.tensorProduct b).coord (u,a) x * E (b u) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    vecCoeff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem counitRightCoeff (a : ι) (x : H ⊗[F] H) :
    b.coord a (TensorProduct.rid F H (E.lTensor H x)) =
    ∑ v, (b.tensorProduct b).coord (a,v) x * E (b v) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    vecCoeff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq ι] in
private theorem antipodeLeftCoeff (hb : Fits b t) (a : ι) (x : H ⊗[F] H) :
    b.coord a (LinearMap.mul' F H (S.rTensor H x)) =
    ∑ u, ∑ v, ∑ w, (b.tensorProduct b).coord (u,v) x * b.coord w (S (b u)) *
      (t.mulCoeff w v a : F) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    leftProdCoeff b t hb, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
private theorem antipodeRightCoeff (hb : Fits b t) (a : ι) (x : H ⊗[F] H) :
    b.coord a (LinearMap.mul' F H (S.lTensor H x)) =
    ∑ u, ∑ v, ∑ w, (b.tensorProduct b).coord (u,v) x * b.coord w (S (b v)) *
      (t.mulCoeff u w a : F) := by
  conv_lhs => rw [expand2 b x]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    rightProdCoeff b t hb, Finset.mul_sum, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
private theorem testLeftUnit {x : F ⊗[F] H} {y : H} :
    x = 1 ⊗ₜ[F] y ↔ ∀ a, b.coord a (TensorProduct.lid F H x) = b.coord a y := by
  rw [← (TensorProduct.lid F H).injective.eq_iff, TensorProduct.lid_tmul, one_smul, testElt b]

omit [Fintype ι] [DecidableEq ι] in
private theorem testRightUnit {x : H ⊗[F] F} {y : H} :
    x = y ⊗ₜ[F] 1 ↔ ∀ a, b.coord a (TensorProduct.rid F H x) = b.coord a y := by
  rw [← (TensorProduct.rid F H).injective.eq_iff, TensorProduct.rid_tmul, one_smul, testElt b]

omit [Fintype ι] [DecidableEq ι] in
private theorem unitCoeff (hb : Fits b t) (a : ι) (x : F) :
    b.coord a (Algebra.linearMap F H x) = x * (t.unitCoeff a : F) := by
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, hb.1]

/-- The nine equation families are equivalent to the Hopf algebra laws. -/
theorem laws_iff_valid (hb : Fits b t) :
    operatorLaws D E S ↔ Valid t (coordinates b D E S) := by
  unfold operatorLaws Valid checks comul counit antipode
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))))
  · rw [testTensor b]
    simp only [transformCoeff b D _ 1, hb.1, oneCoeff b t hb]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      testTensor b, transformCoeff b D _ (b _ * b _), hb.2, prodCoeff b t hb]
    exact Iff.rfl
  · rw [scalarCoeff b E 1]
    simp only [hb.1]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      scalarCoeff b E (b _ * b _), hb.2]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, testTriple b,
      coassocLeftCoeff, coassocRightCoeff]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.comp_apply, TensorProduct.mk_apply, testLeftUnit b,
      counitLeftCoeff, kronecker]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      testRightUnit b, counitRightCoeff, kronecker]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.comp_apply, testElt b, antipodeLeftCoeff b t S hb,
      unitCoeff b t hb]
    exact Iff.rfl
  · simp only [testMap b, LinearMap.comp_apply, testElt b, antipodeRightCoeff b t S hb,
      unitCoeff b t hb]
    exact Iff.rfl

variable (x : Slot ι → F)

def buildD : H →ₗ[F] H ⊗[F] H :=
  b.constr F fun i => (b.tensorProduct b).equivFun.symm (fun z => comul x i z.1 z.2)

def buildE : H →ₗ[F] F := b.constr F (counit x)

def buildS : H →ₗ[F] H :=
  b.constr F fun i => b.equivFun.symm (antipode x i)

private theorem coordRebuild {κ M : Type*} [Fintype κ] [AddCommMonoid M] [Module F M]
    (c : Basis κ F M) (i : κ) (v : κ → F) : c.coord i (c.equivFun.symm v) = v i :=
  congrFun (c.equivFun.apply_symm_apply v) i

omit [DecidableEq ι] in
private theorem coordinates_rebuild :
    coordinates b (buildD b x) (buildE b x) (buildS b x) = x := by
  funext k
  rcases k with ⟨i,a,c⟩ | i | ⟨i,a⟩
  · simp only [coordinates, buildD, Basis.constr_basis, coordRebuild]
    rfl
  · simp only [coordinates, buildE, Basis.constr_basis]
    rfl
  · simp only [coordinates, buildS, Basis.constr_basis, coordRebuild]
    rfl

/-- Conversely, a solution of the equations gives a Hopf algebra with the prescribed
multiplication and scalar action. -/
@[expose, instance_reducible] def hopfOfTable (hb : Fits b t) (hx : Valid t x) : HopfAlgebra F H :=
  hopfOfLaws _ _ _ ((laws_iff_valid b t (buildD b x) (buildE b x) (buildS b x) hb).mpr
    (by rwa [coordinates_rebuild]))

/-- Reading off the reconstructed structure reproduces all prescribed
coefficients. In particular, this applies to scalar extension of a solution. -/
theorem coordinates_hopfOfTable (hb : Fits b t) (hx : Valid t x) :
    let h := hopfOfTable b t x hb hx
    coordinates b h.comul h.counit h.antipode = x :=
  coordinates_rebuild b x

end Coordinates

section HopfTable

variable {F H : Type*} [Field F] [Ring H] [HopfAlgebra F H]
variable {n : ℕ} {d : Fin n → ℕ}

/-- Any splitting of the underlying algebra gives our coordinate system. -/
theorem tableOfHopf (e : H ≃ₐ[F] SplitAlg F d) : HasSplitTable F d := by
  let b := splitBasis e
  refine ⟨coordinates b Coalgebra.comul Coalgebra.counit (HopfAlgebra.antipode F), ?_⟩
  apply (laws_iff_valid _ _ _ _ _ (split_fits e)).mp
  exact ⟨Bialgebra.comul_one, Bialgebra.mul_compr₂_comul, Bialgebra.counit_one,
    Bialgebra.mul_compr₂_counit, Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul,
    Coalgebra.lTensor_counit_comp_comul, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

end HopfTable

/-- The divisibility statement at a fixed field. The small universes for
A and W suffice since over the algebraic closure of ℚ we apply this only
to a finite matrix product and its simple left ideals. -/
@[expose] def DegreeBoundAt (F : Type) [Field F] : Prop :=
  ∀ (A W : Type) [Ring A] [HopfAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [AddCommGroup W] [Module A W] [Module F W] [IsScalarTower F A W]
    [IsSimpleModule A W] [FiniteDimensional F W],
    Module.finrank F W ∣ Module.finrank F A

/-- Use the specialized table to build a semisimple Hopf algebra, then
test its column ideals. -/
theorem splitDegreeBound_of_degreeBound {F : Type} [Field F] (h : DegreeBoundAt F) :
    SplitDegreeBound F := by
  rintro n d hd ⟨x, hx⟩
  let e : SplitAlg F d ≃ₐ[F] SplitAlg F d := AlgEquiv.refl
  let := hopfOfTable (splitBasis e) (matrixTable d) x (split_fits e) hx
  let := semisimple_of_split e
  apply blocks_dvd_of_leftIdeals e hd
  intro I hs
  exact h (SplitAlg F d) I

/-- **Ground-field reduction.** Divisibility over the algebraic closure of ℚ implies
divisibility over every algebraically closed field of characteristic zero. -/
theorem groundFieldReduction {K H V : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V]
    (bound : DegreeBoundAt (AlgebraicClosure ℚ)) :
    Module.finrank K V ∣ Module.finrank K H :=
  reduceToAlgebraicClosure (V := V) (fun _ _ e => tableOfHopf e)
    (splitDegreeBound_of_degreeBound bound)

/-- The split coordinate statement loses no information at an
algebraically closed field, independently of the characteristic. -/
theorem degreeBound_iff_splitDegreeBound {F : Type} [Field F] [IsAlgClosed F] :
    DegreeBoundAt F ↔ SplitDegreeBound F := by
  refine ⟨splitDegreeBound_of_degreeBound, ?_⟩
  intro h A W _ _ _ _ _ _ _ _ _ _
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  exact degree_dvd_of_blocks e W (h n d hd (tableOfHopf e))

end LeanK6.GroundField
