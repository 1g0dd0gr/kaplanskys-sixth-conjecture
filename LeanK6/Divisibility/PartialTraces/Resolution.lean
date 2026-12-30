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

public import LeanK6.Divisibility.PartialTraces.PartialTrace
public import LeanK6.Algebra.Antipode.Bending
public import LeanK6.Divisibility.PrimeValuations.BoundedPowers

@[expose] public section

/-!
# Finite label resolution, bounded iterates, and bending

The number of columns may vary with the tensor power. The set of simple labels and the
cost of duality are fixed. Each column is assumed to be normalized and its
corresponding row to satisfy the dual estimate. No norm is applied to maps into or out
of B.
-/

noncomputable section
namespace LeanK6.PartialTrace

open Matrix LeanK6.TracePairing
variable {K X B W : Type*} [Field K] [Fintype B] [DecidableEq B]

/-- Precompose a family of matrix coefficients by a scalar matrix. -/
def precomp {D Z : Type*} [Fintype D] (F : D → Matrix B B K) (R : Matrix D Z K) :
    Z → Matrix B B K :=
  fun z => ∑ j, R j z • F j

/-- A fixed presentation of a simple-label action. -/
def fixed {D : Type*} (p : Matrix B W K) (i : Matrix W B K)
    (F : D → Matrix B B K) : D → Matrix W W K :=
  fun d => i * F d * p

abbrev Arrows (X W K : Type*) (n : ℕ) := (Fin (n+1) → X) → Matrix W W K

/-- The coordinate form of a simple-label resolution of each iterate.
Neither integrality nor a power bound is part of this definition. -/
structure Resolution (L : X → Matrix B B K) where
  card : ℕ
  rank : Fin card → ℕ
  simple : ∀ y, Fin (rank y) → Matrix B B K
  cols : ℕ → ℕ
  label : ∀ n, Fin (cols n) → Fin card
  entry : ∀ n b, Matrix (Fin (rank (label n b))) (Fin (n+1) → X) K
  expand : ∀ n, (fun xs : Fin (n+1) → X => run L xs) =
    ∑ b, precomp (simple (label n b)) (entry n b)

variable {L : X → Matrix B B K} (p : Matrix B W K) (i : Matrix W B K)

def part (R : Resolution L) (n : ℕ) (b : Fin (R.cols n)) : Arrows X W K n :=
  precomp (fixed p i (R.simple (R.label n b))) (R.entry n b)

theorem presented_decomposition (R : Resolution L) (n : ℕ) :
    (presented L p i (m := n+1)) = ∑ b, part p i R n b := by
  funext xs
  have h := congrFun (R.expand n) xs
  simp only [Finset.sum_apply] at h
  simp only [presented, h, Finset.sum_apply, part, precomp, fixed,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Norm facts needed for the finite-label resolution.
The inequality on rows is written without subtraction, including at +∞.
The final two fields impose ultrametricity only on admissible maps. -/
structure ResolutionNorms (R : Resolution L)
    (sA : ∀ n, Arrows X W K n → Value) where
  fixedNorm : ∀ y, (Fin (R.rank y) → Matrix W W K) → Value
  column : ∀ n, Fin (R.cols n) → Value
  row : ∀ n, Fin (R.cols n) → Value
  dual : Fin R.card → ℝ
  gap : ℝ
  unitColumn : ∀ n b, 0 ≤ column n b
  gapRow : ∀ n b, (dual (R.label n b) : Value) ≤ row n b + (gap : Value)
  compose : ∀ n b, fixedNorm (R.label n b) (fixed p i (R.simple (R.label n b))) +
      (column n b + row n b) ≤ sA n (part p i R n b)
  good : ∀ n, Arrows X W K n → Prop
  goodPart : ∀ n b, good n (part p i R n b)
  zero : ∀ n, good n 0 ∧ sA n 0 = ⊤
  add : ∀ n a b, good n a → good n b →
    good n (a+b) ∧ min (sA n a) (sA n b) ≤ sA n (a+b)

private theorem finite_lower {Y : Type*} [Finite Y] (s : Y → Value) :
    ∃ c : ℝ, ∀ y, (c : Value) ≤ s y := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun y => (s y).untopD 0)).bddBelow
  refine ⟨c, fun y => ?_⟩
  have h : c ≤ (s y).untopD 0 := hc (Set.mem_range_self y)
  induction e : s y using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    rw [e] at h
    exact WithTop.coe_le_coe.mpr h

theorem bounded_of_resolution (R : Resolution L)
    (sA : ∀ n, Arrows X W K n → Value) (N : ResolutionNorms p i R sA) :
    ∃ c : ℝ, ∀ n, (c : Value) ≤ sA n (presented L p i) := by
  obtain ⟨c,hc⟩ := finite_lower
    (fun y => N.fixedNorm y (fixed p i (R.simple y)) + ((N.dual y - N.gap : ℝ) : Value))
  refine ⟨c, fun n => ?_⟩
  rw [presented_decomposition p i R n]
  have h : N.good n (∑ b, part p i R n b) ∧
      (c : Value) ≤ sA n (∑ b, part p i R n b) := by
    apply Finset.sum_induction _
      (fun x => N.good n x ∧ (c : Value) ≤ sA n x)
    · intro a b ha hb
      obtain ⟨hg,hv⟩ := N.add n a b ha.1 hb.1
      exact ⟨hg,(le_min ha.2 hb.2).trans hv⟩
    · exact ⟨(N.zero n).1, (N.zero n).2.symm ▸ le_top⟩
    · intro b _
      refine ⟨N.goodPart n b, (hc (R.label n b)).trans (le_trans ?_ (N.compose n b))⟩
      apply add_le_add le_rfl
      apply le_trans _ (le_add_of_nonneg_left (N.unitColumn n b))
      apply (WithTop.add_le_add_iff_right (show (N.gap : Value) ≠ ⊤ from WithTop.coe_ne_top)).mp
      rw [← WithTop.coe_add, sub_add_cancel]
      exact N.gapRow n b
  exact h.2


section Bend

/-- Integrality in the equivariant endomorphism algebra implies integrality in matrix
coordinates. -/
theorem bounded_image {A D : Type*} [Semiring A] [Semiring D] [Algebra K A] [Algebra K D]
    {v : K → ℝ} {T : A} (hv : InBoundedMonoid v T) (f : A →ₐ[K] D) :
    InBoundedMonoid v (f T) := by
  obtain ⟨S,hS,n,Z,hZ⟩ := hv
  refine ⟨S.map f, Submonoid.mem_map.mpr ⟨T,hS,rfl⟩, n, fun j => f (Z j), ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submonoid.mem_map.mp hy
  obtain ⟨c,hc,he⟩ := hZ x hx
  refine ⟨c,hc,?_⟩
  rw [he, map_sum]
  simp only [map_smul]

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Four (V : Type*) := (V × V) × (V × V)

def straighten (F : (V × V) → (V × V) → Matrix B B K) :
    Four V → Matrix B B K :=
  fun z => F z.1 z.2

def outerBend (r : Four V → K) : Matrix (V × V) (V × V) K :=
  Matrix.of fun x u => r (u,x)

omit [DecidableEq B] [Fintype V] [DecidableEq V] in
theorem outerBend_eq (F : (V × V) → (V × V) → Matrix B B K) :
    outerBend (ptr (straighten F)) = bent F := rfl

/-- Split coordinates for the equivariant subalgebra and the structural
bend on the specified input. This does not require extending a norm to the
ambient full matrix algebra. -/
structure BendNorm (v : K → ℝ) (r : Four V → K) (sr : Value) where
  algebra : Subalgebra K (Matrix (V × V) (V × V) K)
  s : algebra → Value
  one : 0 ≤ s 1
  mul : ∀ a b, s a + s b ≤ s (a*b)
  dim : ℕ
  basis : Module.Basis (Fin dim) K algebra
  split : ∀ a, 0 ≤ s a → ∀ j, AtLeast v 0 (basis.repr a j)
  eligible : outerBend r ∈ algebra
  noLoss : sr ≤ s ⟨outerBend r,eligible⟩

theorem bounded_on_bend {v : K → ℝ} {r : Four V → K} {sr : Value}
    (N : BendNorm v r sr) (h : 0 ≤ sr) :
    InBoundedMonoid v (outerBend r) :=
  bounded_image (inBoundedMonoid_of_norm N.s N.one N.mul N.basis N.split
    (h.trans N.noLoss)) N.algebra.val

variable [Fintype W] [DecidableEq W]
variable {p₀ : ℕ} {v : K → ℝ}

/-- The complete step from a normed finite-label resolution of the
iterates and the §7.1 hypotheses to the bounded monoid used in §7.2. -/
theorem bounded_of_stages (hi : p * i = 1) (hv : NormalizedAt p₀ v)
    (hdense : DenseScalings v)
    (F : (V × V) → (V × V) → Matrix B B K) (sR : (Four V → K) → Value)
    (S : Stages (straighten F) p i v sR)
    (R : Resolution (straighten F)) (N : ResolutionNorms p i R S.sA)
    (D : BendNorm v (ptr (straighten F)) (sR (ptr (straighten F)))) :
    InBoundedMonoid v (bent F) := by
  rw [← outerBend_eq F]
  exact bounded_on_bend D
    (integral_of_bounded_stages _ p i hi hv hdense sR S
      (bounded_of_resolution p i R S.sA N))


end Bend

/-- The presentation and estimates used to bound powers and establish
integrality. -/
structure Controlled {V : Type*} [Fintype V] [DecidableEq V]
    (v : K → ℝ) (F : (V × V) → (V × V) → Matrix B B K) where
  size : ℕ
  epi : Matrix B (Fin size) K
  sectionMap : Matrix (Fin size) B K
  split : epi * sectionMap = 1
  sR : (Four V → K) → Value
  stages : Stages (straighten F) epi sectionMap v sR
  decomposition : Resolution (straighten F)
  norms : ResolutionNorms epi sectionMap decomposition stages.sA
  bend : BendNorm v (ptr (straighten F)) (sR (ptr (straighten F)))

theorem Controlled.bounded {V : Type*} [Fintype V] [DecidableEq V]
    {p₀ : ℕ} {v : K → ℝ} (hv : NormalizedAt p₀ v)
    (hdense : DenseScalings v) {F : (V × V) → (V × V) → Matrix B B K}
    (C : Controlled v F) : InBoundedMonoid v (bent F) :=
  bounded_of_stages C.epi C.sectionMap C.split hv hdense F C.sR
    C.stages C.decomposition C.norms C.bend

end LeanK6.PartialTrace
