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

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 650000

/-!
# Homogeneous cokernels of locally surjective maps in §3.4

Take f = central insertion on third Hochschild homology, I = colors, R = invariant
algebra, a = ideal of full-content elements. The results here start with surjectivity
of the localized module maps. The argument allows nilpotents and zero divisors.

At each step choose one factor for each coordinate, sharing a choice when the same
factor supplies two coordinates. The cost is bounded by the number of colors times the
largest degree of a generator.
-/

noncomputable section
namespace LeanK6.ColoredSpheres

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Clear both the representative denominator and the extra denominator
from equality in a localized module. -/
theorem clearDenominator (S : Submonoid R) (f : M →ₗ[R] N)
    (hf : Function.Surjective (LocalizedModule.map S f)) (y : N) :
    ∃ s : S, (s : R) • y ∈ LinearMap.range f := by
  obtain ⟨z,hz⟩ := hf (LocalizedModule.mk y 1)
  revert hz
  refine LocalizedModule.induction_on (fun x s h => ?_) z
  rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at h
  obtain ⟨u,hu⟩ := h
  rw [one_smul, Submonoid.smul_def, Submonoid.smul_def,
    Submonoid.smul_def, ← mul_smul] at hu
  exact ⟨u * s, (u : R) • x, by rw [map_smul]; exact hu⟩

/-- Local surjectivity away from the closed set defined by the ideal. -/
def SurjAway (a : Ideal R) (f : M →ₗ[R] N) : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
    Function.Surjective (LocalizedModule.map m.primeCompl f)

/-- Uniform over the full ideal, for a single target element.
No finiteness of the source or target is needed here. -/
theorem powerForOne [IsNoetherianRing R] [IsJacobsonRing R]
    (a : Ideal R) (f : M →ₗ[R] N) (hf : SurjAway a f) (y : N) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, r • y ∈ LinearMap.range f := by
  let b : Ideal R := (LinearMap.range f).comap (LinearMap.toSpanSingleton R N y)
  have hr : a ≤ b.radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson]
    refine le_sInf ?_
    intro m hm
    obtain ⟨hb, hmax⟩ := hm
    by_contra hbad
    obtain ⟨s,hs⟩ := clearDenominator m.primeCompl f (hf m hbad) y
    exact s.property (hb (show (s : R) ∈ b from hs))
  obtain ⟨h,hh⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr
    ((isNoetherianRing_iff_ideal_fg R).mp inferInstance a)
  exact ⟨h, fun _ hr' => hh hr'⟩

private theorem finite_exponent_bound {A : Type*} [Finite A] (f : A → ℕ) :
    ∃ c : ℕ, ∀ a : A, f a ≤ c := by
  classical
  letI := Fintype.ofFinite A
  exact ⟨Finset.univ.sup f, fun a => Finset.le_sup (f:=f) (Finset.mem_univ a)⟩

variable {ι γ I : Type*} [Fintype ι] [Finite γ]

/-- One strictly positive exponent works on a finite list simultaneously. -/
theorem powerForFamily [IsNoetherianRing R] [IsJacobsonRing R]
    (a : Ideal R) (f : M →ₗ[R] N) (hf : SurjAway a f) (y : γ → N) :
    ∃ h : ℕ, 0 < h ∧ ∀ j, ∀ r ∈ a ^ h, r • y j ∈ LinearMap.range f := by
  choose h hh using fun j => powerForOne a f hf (y j)
  obtain ⟨u,hu⟩ := finite_exponent_bound h
  exact ⟨u + 1, Nat.succ_pos _, fun j r hr =>
    hh j r (Ideal.pow_le_pow_right ((hu j).trans (Nat.le_succ u)) hr)⟩

/-- The content of a monomial is the sum of the multidegrees of its factors. -/
def content (d : ι → I → ℕ) (e : ι → ℕ) (i : I) : ℕ :=
  ∑ j, e j * d j i

def mon (x : ι → R) (e : ι → ℕ) : R := ∏ j, (x j) ^ (e j)

/-- Multiplication of monomials adds their exponent vectors. -/
theorem mon_add (x : ι → R) (e p : ι → ℕ) :
    mon x (e+p) = mon x e * mon x p := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Choose at most one occurrence for each coordinate. If several
coordinates choose the same generator, one occurrence suffices. -/
theorem pack [Fintype I] (d : ι → I → ℕ) (M : ℕ) (hM : ∀ j i, d j i ≤ M)
    (e : ι → ℕ) (he : ∀ i, 0 < content d e i) :
    ∃ p : ι → ℕ, p ≤ e ∧ (∀ i, 0 < content d p i) ∧
      ∀ i, content d p i ≤ Fintype.card I * M := by
  classical
  have pick (i : I) : ∃ j : ι, 0 < e j * d j i := by
    by_contra! h
    have hz : content d e i = 0 :=
      Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (h j))
    exact (he i).ne' hz
  choose j hj using pick
  let s := Finset.univ.image j
  let p : ι → ℕ := fun t => if t ∈ s then 1 else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro t
    by_cases h : t ∈ s
    · rw [show p t = 1 by simp [p, h]]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Nat.pos_of_ne_zero (fun h₀ => (hj i).ne' (by rw [h₀, zero_mul]))
    simp [p, h]
  · intro i
    have h : j i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hd : 0 < d (j i) i :=
      Nat.pos_of_ne_zero (fun h₀ => (hj i).ne' (by rw [h₀, mul_zero]))
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun t => p t * d t i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j i)))
    simpa [p, h] using hd
  intro i
  calc
    content d p i = ∑ t ∈ s, d t i := by
      simp [content, p, ite_mul, ← Finset.sum_filter]
    _ ≤ ∑ _t ∈ s, M := Finset.sum_le_sum (fun t _ => hM t i)
    _ = s.card * M := by simp
    _ ≤ Fintype.card I * M :=
      Nat.mul_le_mul_right _ (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

/-- Remove a full-content subproduct, then apply the induction to the
remaining monomial. Each step costs at most |I| times the degree bound. -/
theorem highMonomial [Fintype I] (x : ι → R) (a : Ideal R) (d : ι → I → ℕ)
    (ha : ∀ p, (∀ i, 0 < content d p i) → mon x p ∈ a)
    (M : ℕ) (hM : ∀ j i, d j i ≤ M) (e : ι → ℕ) (h : ℕ)
    (he : ∀ i, h * (Fintype.card I * M) < content d e i) :
    mon x e ∈ a ^ h := by
  induction h generalizing e with
  | zero => simp
  | succ h ih =>
    obtain ⟨p, hp, full, bound⟩ := pack d M hM e
      (fun i => lt_of_le_of_lt (Nat.zero_le _) (he i))
    let q := e - p
    have hq : p + q = e := funext fun j => Nat.add_sub_of_le (hp j)
    have hm : mon x q ∈ a ^ h := by
      apply ih
      intro i
      have hc : content d p i + content d q i = content d e i := by
        rw [← hq]
        simp only [content, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have a₁ := he i
      rw [Nat.succ_mul] at a₁
      have a₂ := bound i
      omega
    rw [← hq, mon_add, pow_succ']
    exact Ideal.mul_mem_mul (ha p full) hm


variable {k : Type*} [Field k] [Algebra k R] [Module k N] [IsScalarTower k R N]

omit [Finite γ] in
/-- Induction on algebra and module generation extends a linear property of homogeneous
monomials to the module. -/
theorem byMonomials (x : ι → R) (y : γ → N)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hy : Submodule.span R (Set.range y) = ⊤)
    (P : N → Prop) (hzero : P 0)
    (hadd : ∀ u v, P u → P v → P (u+v))
    (hsmul : ∀ c : k, ∀ u, P u → P (c • u))
    (hmon : ∀ e j, P (mon x e • y j)) (z : N) : P z := by
  classical
  have extend (r : R) : ∀ v : N, (∀ e, P (mon x e • v)) →
      ∀ e, P (mon x e • (r • v)) := by
    have hr : r ∈ Algebra.adjoin k (Set.range x) := by rw [hx]; exact Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem u hu =>
        obtain ⟨l,rfl⟩ := hu
        intro v hv e
        let p : ι → ℕ := fun j => if l = j then 1 else 0
        have hp : mon x p = x l := by simp [mon,p,apply_ite]
        rw [← mul_smul, ← hp, ← mon_add]
        exact hv _
    | algebraMap c =>
        intro v hv e
        rw [IsScalarTower.algebraMap_smul, smul_comm]
        exact hsmul c _ (hv _)
    | add a b ha hb ia ib =>
        intro v hv e
        rw [add_smul, smul_add]
        exact hadd _ _ (ia v hv e) (ib v hv e)
    | mul a b ha hb ia ib =>
        intro v hv e
        rw [mul_smul]
        exact ia _ (ib v hv) e
  have every (v : N) : ∀ e, P (mon x e • v) := by
    have hv : v ∈ Submodule.span R (Set.range y) := by rw [hy]; exact Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem u hu =>
        obtain ⟨j,rfl⟩ := hu
        exact fun e => hmon e j
    | zero => intro e; rwa [smul_zero]
    | add a b _ _ ia ib =>
        intro e
        rw [smul_add]
        exact hadd _ _ (ia e) (ib e)
    | smul a v _ iv => exact extend a v iv
  simpa [mon] using every z 0

variable [Finite I]

open scoped Classical in
/-- The input projection law is precisely homogeneous degree on generators
and their monomials. No coherence is required elsewhere. -/
structure Homogeneous (k : Type*) [Field k] [Algebra k R] [Module k N]
    (I ι γ : Type*) [Fintype ι] (a : Ideal R) where
  x : ι → R
  y : γ → N
  d : ι → I → ℕ
  shift : γ → I → ℕ
  genR : Algebra.adjoin k (Set.range x) = ⊤
  genN : Submodule.span R (Set.range y) = ⊤
  full : ∀ e, (∀ i, 0 < content d e i) → mon x e ∈ a
  proj : (I → ℕ) → N →ₗ[k] N
  proj_mon : ∀ α e j, proj α (mon x e • y j) =
    if α = content d e + shift j then mon x e • y j else 0

/-- Local surjectivity off the partial-content locus implies surjectivity
onto *all* homogeneous components in one positive orthant. -/
theorem highSurj (a : Ideal R) (f : M →ₗ[R] N)
    (D : Homogeneous (N := N) k I ι γ a)
    (hf : SurjAway a f) :
    ∃ c : ℕ, ∀ α : I → ℕ, (∀ i, c ≤ α i) →
      ∀ z, D.proj α z ∈ LinearMap.range f := by
  classical
  letI : Algebra.FiniteType k R :=
    ⟨Subalgebra.fg_def.mpr ⟨Set.range D.x, Set.finite_range _, D.genR⟩⟩
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  letI := Fintype.ofFinite I
  obtain ⟨h,_,hh⟩ := powerForFamily a f hf D.y
  obtain ⟨M, hM⟩ := finite_exponent_bound (fun p : ι × I => D.d p.1 p.2)
  obtain ⟨c,hc⟩ := finite_exponent_bound (fun p : γ × I =>
    h * (Fintype.card I * M) + D.shift p.1 p.2)
  refine ⟨c+1, ?_⟩
  intro α hα
  apply byMonomials D.x D.y D.genR D.genN
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro t u hu
    rw [map_smul, ← IsScalarTower.algebraMap_smul R t]
    exact Submodule.smul_mem _ _ hu
  · intro e j
    rw [D.proj_mon]
    split
    · next eq =>
        apply hh j
        apply highMonomial D.x a D.d D.full M (fun j i => hM (j, i)) e h
        intro i
        have b : h * (Fintype.card I * M) + D.shift j i ≤ c := hc (j,i)
        have v := hα i
        rw [eq, Pi.add_apply] at v
        omega
    · exact Submodule.zero_mem _

end LeanK6.ColoredSpheres

