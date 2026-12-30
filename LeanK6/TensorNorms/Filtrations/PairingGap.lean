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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual

@[expose] public section

/-!
# The finite pairing estimate and realization of opposite rows

A perfect pairing and a scalar multiple of its inverse are integral in orthonormal
coordinates if and only if their dual norms satisfy the stated gap. For ρ = N² the gap
is 2ν(N). Pulling back the column norm along an injective linear map then realizes all
covectors by a single linear operator with at most this loss, even on a proper
subspace.

The final estimate bounds sums of column-row products for the given coefficients and
pairing.
-/

noncomputable section
namespace LeanK6.Orthogonal
open Module

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ}
variable {W : Type*} [AddCommGroup W] [Module K W] {r : W → WithTop ℝ}
variable {ι κ : Type*} {b : Basis ι K V} {c : Basis κ K W}

/-- Testing on an orthonormal basis loses no value, independently of the
number of terms. -/
theorem IsONB.map_estimate [Finite ι] (a : IsONB w s b) (k : IsNorm w r)
    (F : V →ₗ[K] W) (t : WithTop ℝ) (ht : ∀ i, t ≤ r (F (b i))) (x : V) :
    t + s x ≤ r (F x) := by
  classical
  let := Fintype.ofFinite ι
  have he := congrArg F (b.sum_repr x)
  rw [← he,map_sum]
  apply k.sum
  intro i _
  rw [map_smul,k.smul,add_comm t]
  exact add_le_add (a.coord x i) (ht i)

theorem IsONB.contraction [Finite ι] (a : IsONB w s b) (k : IsNorm w r)
    (F : V →ₗ[K] W) (ht : ∀ i, 0 ≤ r (F (b i))) (x : V) : s x ≤ r (F x) := by
  simpa only [zero_add] using a.map_estimate k F 0 ht x

/-- Every linear map out of an orthonormally coordinatized finite
domain is bounded. The statement includes maps and spaces of rank zero. -/
theorem IsONB.map_bounded [Finite ι] (a : IsONB w s b) (k : IsNorm w r)
    (F : V →ₗ[K] W) : ∃ C : ℝ, ∀ x, s x ≤ (C : WithTop ℝ) + r (F x) := by
  obtain ⟨t,ht⟩ := (Set.finite_range (fun i => (r (F (b i))).untopD 0)).bddBelow
  have hb (i : ι) : (t : WithTop ℝ) ≤ r (F (b i)) := by
    have hi : t ≤ (r (F (b i))).untopD 0 := ht (Set.mem_range_self i)
    induction e : r (F (b i)) using WithTop.recTopCoe with
    | top => exact le_top
    | coe u =>
      rw [e] at hi
      exact WithTop.coe_le_coe.mpr hi
  refine ⟨-t,fun x => ?_⟩
  have hx := add_le_add_right (a.map_estimate k F _ hb x) ((-t : ℝ) : WithTop ℝ)
  rwa [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at hx

/-- The bounded-distance property follows from the three norm laws over the field of §5. -/
theorem IsNorm.bounded_distance [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) {s' : V → WithTop ℝ} (h' : IsNorm w s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, s x ≤ (C : WithTop ℝ) + s' x ∧ s' x ≤ (C : WithTop ℝ) + s x := by
  obtain ⟨_,a⟩ := h.basis B hw
  obtain ⟨_,a'⟩ := h'.basis B hw
  obtain ⟨u,hu⟩ := a.map_bounded h' LinearMap.id
  obtain ⟨v,hv⟩ := a'.map_bounded h LinearMap.id
  refine ⟨max 0 (max u v),le_max_left _ _,fun x => ⟨?_,?_⟩⟩
  · exact (hu x).trans (add_le_add_left
      (WithTop.coe_le_coe.mpr ((le_max_left u v).trans (le_max_right _ _))) _)
  exact (hv x).trans (add_le_add_left
    (WithTop.coe_le_coe.mpr ((le_max_right u v).trans (le_max_right _ _))) _)

/-- Exact variant of the infimum over all nonzero vectors. The relation
`t + s x = w (f x)` uniquely specifies the difference at nonzero x,
including when the functional vanishes. -/
theorem IsNorm.dual_inf [FiniteDimensional K V] [Nontrivial V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (f : Dual K V) :
    IsLeast {t | ∃ x, x ≠ 0 ∧ t + s x = w (f x)} (dual w s f) := by
  obtain ⟨x,hx,he⟩ := (h.dual_minimum B hw f).1
  have hne : x ≠ 0 := by
    intro hx0
    rw [hx0,h.zero] at hx
    exact WithTop.coe_ne_top (a := (0:ℝ)) hx.symm
  refine ⟨⟨x,hne,by rw [hx,add_zero,he]⟩,?_⟩
  rintro t ⟨y,hy,het⟩
  apply (WithTop.add_le_add_iff_right (show s y ≠ ⊤ from mt (h.top y).mp hy)).mp
  rw [het]
  exact h.dual_le B hw _ _

/-- Trace-type gap for a perfect pairing. The orientation is
`e y x`, with y a row and x a column. -/
structure PairingGap (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ)
    (r : W → WithTop ℝ) (e : W ≃ₗ[K] Dual K V) (γ : WithTop ℝ) : Prop where
  lower : ∀ y, r y ≤ dual w s (e y)
  upper : ∀ y, dual w s (e y) ≤ γ + r y

/-- Integrality of the pairing matrix and the scalar multiple of the
inverse matrix gives the two-sided gap. In the application ρ = N².
Neither a diagonal pairing nor a common basis for the two spaces is assumed. -/
theorem IsONB.pairing_gap [Finite ι] [Finite κ] [DecidableEq ι]
    (a : IsONB w s b) (d : IsONB w r c) (e : W ≃ₗ[K] Dual K V) (ρ : K)
    (hP : ∀ j i, 0 ≤ w (e (c j) (b i)))
    (hI : ∀ i j, 0 ≤ w (ρ * c.repr (e.symm (b.dualBasis i)) j)) :
    PairingGap w s r e (w ρ) := by
  constructor
  · apply d.contraction a.dualBasis.norm e.toLinearMap
    intro j
    apply (a.dualBasis (e (c j)) 0).mpr
    intro i
    rw [Basis.dualBasis_repr]
    exact hP j i
  · let F := ρ • e.symm.toLinearMap
    have hF (i : ι) : 0 ≤ r (F (b.dualBasis i)) := by
      apply (d _ _).mpr
      intro j
      rw [show F = ρ • e.symm.toLinearMap from rfl,LinearMap.smul_apply,map_smul,
        smul_apply,smul_eq_mul]
      exact hI i j
    intro y
    have he := a.dualBasis.contraction d.norm F hF (e y)
    change dual w s (e y) ≤ r (ρ • e.symm (e y)) at he
    rwa [e.symm_apply_apply,d.norm.smul] at he

theorem IsONB.square_gap [Finite ι] [Finite κ] [DecidableEq ι]
    (a : IsONB w s b) (d : IsONB w r c) (e : W ≃ₗ[K] Dual K V) (N : K)
    (hP : ∀ j i, 0 ≤ w (e (c j) (b i)))
    (hI : ∀ i j, 0 ≤ w (N^2 * c.repr (e.symm (b.dualBasis i)) j)) :
    PairingGap w s r e (w N + w N) := by
  have h := a.pairing_gap d e (N^2) hP hI
  rwa [sq,w.map_mul] at h

variable {e : W ≃ₗ[K] Dual K V} {γ : WithTop ℝ}

theorem PairingGap.evaluate [FiniteDimensional K V] (G : PairingGap w s r e γ)
    (h : IsNorm w s) (B : ScalarBalls w) (hw : Function.Surjective w) (y : W) (x : V) :
    r y + s x ≤ w (e y x) :=
  (add_le_add_left (G.lower y) _).trans (h.dual_le B hw _ _)

/-- The coefficient condition holds for every pair of orthonormal bases. -/
theorem IsONB.pairing_gap_iff [Finite ι] [Finite κ] [DecidableEq ι]
    (a : IsONB w s b) (d : IsONB w r c) (e : W ≃ₗ[K] Dual K V) (ρ : K) :
    PairingGap w s r e (w ρ) ↔
      (∀ j i, 0 ≤ w (e (c j) (b i))) ∧
      (∀ i j, 0 ≤ w (ρ * c.repr (e.symm (b.dualBasis i)) j)) := by
  refine ⟨fun G => ⟨fun j i => ?_,fun i j => ?_⟩,fun H => a.pairing_gap d e ρ H.1 H.2⟩
  · have h := G.lower (c j)
    rw [d.unit] at h
    exact (a.bound _ _).mp ((a.dual_iff _ _).mp h) i
  · have h := G.upper (e.symm (b.dualBasis i))
    rw [e.apply_symm_apply,a.dualBasis.unit] at h
    rw [w.map_mul]
    exact h.trans (add_le_add_right (d.coord _ j) _)

variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A linear retraction for an arbitrary column embedding. The input
space carries precisely the pullback norm. -/
theorem IsNorm.retraction [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (j : U →ₗ[K] V)
    (hj : Function.Injective j) :
    ∃ R : V →ₗ[K] U, (∀ x, R (j x) = x) ∧ ∀ y, s y ≤ s (j (R y)) := by
  obtain ⟨P,hP,hc⟩ := h.projection B hw (LinearMap.range j)
  let E := LinearEquiv.ofInjective j hj
  refine ⟨E.symm.toLinearMap.comp P,fun x => ?_,fun y => ?_⟩
  · change E.symm (P (E x : V)) = x
    rw [hP,E.symm_apply_apply]
  · have hy : j (E.symm (P y)) = (P y : V) :=
      congrArg Subtype.val (E.apply_symm_apply (P y))
    change s y ≤ s (j (E.symm (P y)))
    rw [hy]
    exact hc y

/-- Extend along an embedding, preserving the dual norm simultaneously
for all rows. This is the form needed for columns x ↦ fₓ u. -/
theorem IsNorm.extend_along [FiniteDimensional K V] [FiniteDimensional K U] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (j : U →ₗ[K] V)
    (hj : Function.Injective j) :
    ∃ A : Dual K U →ₗ[K] Dual K V, (∀ f x, A f (j x) = f x) ∧
      ∀ f, dual w s (A f) = dual w (s ∘ j) f := by
  obtain ⟨R,hR,hc⟩ := h.retraction B hw j hj
  have hu := h.pullback j hj
  refine ⟨R.dualMap,fun f x => ?_,fun f => ?_⟩
  · rw [LinearMap.dualMap_apply,hR]
  apply le_antisymm
  · apply (hu.dual_iff B hw _ _).mpr
    intro x
    have hi := h.dual_le B hw (R.dualMap f) (j x)
    rwa [LinearMap.dualMap_apply,hR] at hi
  · apply (h.dual_iff B hw _ _).mpr
    intro x
    exact (add_le_add_right (hc x) _).trans (hu.dual_le B hw f (R x))

/-- Realize every column covector by an opposite arrow with at most
the trace-gap loss. One linear choice of representatives works for all
covectors. In particular the loss does not grow with the dimension. -/
theorem PairingGap.rows [FiniteDimensional K V] [FiniteDimensional K U]
    (G : PairingGap w s r e γ) (h : IsNorm w s) (B : ScalarBalls w)
    (hw : Function.Surjective w) (j : U →ₗ[K] V) (hj : Function.Injective j) :
    ∃ L : Dual K U →ₗ[K] W, (∀ f x, e (L f) (j x) = f x) ∧
      ∀ f, r (L f) ≤ dual w (s ∘ j) f ∧ dual w (s ∘ j) f ≤ γ + r (L f) := by
  obtain ⟨A,hA,he⟩ := h.extend_along B hw j hj
  let L := e.symm.toLinearMap.comp A
  have hf (f) : e (L f) = A f := e.apply_symm_apply _
  refine ⟨L,fun f x => ?_,fun f => ?_⟩
  · rw [hf,hA]
  have h₁ := G.lower (L f)
  have h₂ := G.upper (L f)
  rw [hf,he] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- A family of trace-dual rows for normalized columns, with a uniform
additive loss in every row. -/
theorem PairingGap.orthonormal_rows [FiniteDimensional K V] [FiniteDimensional K U]
    (G : PairingGap w s r e γ) (h : IsNorm w s) (B : ScalarBalls w)
    (hw : Function.Surjective w) (j : U →ₗ[K] V) (hj : Function.Injective j)
    {τ : Type*} [Finite τ] [DecidableEq τ] {d : Basis τ K U}
    (hd : IsONB w (s ∘ j) d) :
    ∃ p : τ → W, (∀ i l, e (p i) (j (d l)) = if i = l then 1 else 0) ∧
      ∀ i, r (p i) ≤ 0 ∧ 0 ≤ γ + r (p i) := by
  obtain ⟨L,hL,he⟩ := G.rows h B hw j hj
  refine ⟨fun i => L (d.dualBasis i),fun i l => ?_,fun i => ?_⟩
  · simp only [hL,Basis.dualBasis_apply_self,eq_comm (a := l)]
  · simpa only [hd.dualBasis.unit] using he (d.dualBasis i)

/-- An arbitrary finite sum preserves a common bound on the additive loss. -/
theorem IsNorm.sum_shift (h : IsNorm w s) {δ t : WithTop ℝ} {f : ι → V} {F : Finset ι}
    (hf : ∀ i ∈ F, t ≤ δ + s (f i)) : t ≤ δ + s (∑ i ∈ F, f i) := by
  apply Finset.sum_induction f (fun x => t ≤ δ + s x) _ _ hf
  · intro x y hx hy
    have hxy := add_le_add_right (h.add x y) δ
    rw [add_min] at hxy
    exact (le_min hx hy).trans hxy
  · change t ≤ δ + s 0
    rw [h.zero,WithTop.add_top]
    exact le_top

omit [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] in
/-- The Schur formula expresses the projection as a sum of scaled column-row products,
giving a dimension-independent bound on its norm. -/
theorem IsNorm.row_sum {E : Type*} [AddCommGroup E] [Module K E]
    {a : E → WithTop ℝ} (ha : IsNorm w a) (m : V → W → E)
    (hm : ∀ x y, s x + r y ≤ a (m x y)) (F : Finset ι)
    (x : ι → V) (y : ι → W) (d : ι → K)
    (hx : ∀ i ∈ F, 0 ≤ s (x i)) (hy : ∀ i ∈ F, 0 ≤ γ + r (y i))
    (hd : ∀ i ∈ F, 0 ≤ w (d i)) :
    0 ≤ γ + a (∑ i ∈ F, d i • m (x i) (y i)) := by
  apply ha.sum_shift
  intro i hi
  rw [ha.smul]
  apply (hy i hi).trans
  apply add_le_add_right
  exact (le_add_of_nonneg_left (hx i hi)).trans
    ((hm _ _).trans (le_add_of_nonneg_left (hd i hi)))

end LeanK6.Orthogonal
