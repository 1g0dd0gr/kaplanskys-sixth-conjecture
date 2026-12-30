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

public import LeanK6.ColoredSpheres.InvariantHomology.Dimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

variable {A : Type*} [Ring A] [Algebra k A] {ρ : J →ₐ[k] Module.End k A}
  {δ : A →ₐ[k] A} {W : Submodule k A}

theorem low_span {m : ℕ} (h : W ^ (m+1) ≤ slice ρ W (m+1))
    (S : Type*) [CommRing S] [Algebra k S] [Algebra S A] [IsScalarTower k S A]
    (hc : ∀ i ≤ m+1, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x)
    (V : Submodule S A) (hV : below W m ≤ V.restrictScalars k) (n : ℕ) :
    W ^ n ≤ V.restrictScalars k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : m+1 ≤ n
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add]
      have hd : W ^ (m+1) * W ^ d ≤ slice ρ W (m+1) * W ^ d := mul_left_mono (a:=W ^ d) h
      apply hd.trans
      rw [slice,Submodule.iSup_mul]
      refine iSup_le fun j => ?_
      rw [Submodule.iSup_mul]
      refine iSup_le fun hj => ?_
      rw [mul_assoc,← pow_add,Submodule.mul_le]
      intro x hx y hy
      obtain ⟨r,rfl⟩ := hc (m+1-j) (by omega) x hx
      rw [← Algebra.smul_def]
      exact V.smul_mem r (ih (j+d) (by omega) hy)
    · exact (below_le (by omega : n ≤ m)).trans hV

theorem low_finite (G : Generated ρ δ W) {m : ℕ} (h : W ^ (m+1) ≤ slice ρ W (m+1))
    (S : Type*) [CommRing S] [Algebra k S] [Algebra S A] [IsScalarTower k S A]
    (hc : ∀ i ≤ m+1, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x) :
    Module.Finite S A := by
  obtain ⟨s,hs⟩ := below_fg G.fg m
  let V := Submodule.span S (↑s : Set A)
  have hV : below W m ≤ V.restrictScalars k := by
    rw [← hs]
    exact Submodule.span_le.mpr fun _ hx => Submodule.subset_span hx
  have htop := iSup_le (low_span h S hc V hV)
  rw [G.total] at htop
  exact ⟨s,eq_top_iff.mpr fun x _ => htop (Submodule.mem_top (x:=x))⟩

theorem fixed_left (G : Generated ρ δ W) {x : A} (hx : x ∈ invSpace ρ) (g : J) (y : A) :
    ρ g (x*y) = x * ρ g y := by
  have h := congrArg (acts ρ y) (sum_counit_smul (ℛ k g))
  simp only [map_sum,map_smul,acts_apply] at h
  rw [G.compat g]
  simp only [hx _,smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum]
  rw [h]

variable [IsSemisimpleRing J]

theorem invariants_low (G : Generated ρ δ W) {m : ℕ} (h : W ^ (m+1) ≤ slice ρ W (m+1))
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A))
    (hinv : ∀ r, algebraMap R A r ∈ invSpace ρ)
    (S : Subalgebra k R)
    (hc : ∀ i ≤ m+1, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x) :
    Function.Surjective S.val := by
  obtain ⟨e,he,hi⟩ := normalized_integral k J
  have inv (y : A) : ρ e y ∈ invSpace ρ := by
    intro g
    rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl
  let p : A →ₗ[S] A :=
    { toFun := ρ e
      map_add' := map_add (ρ e)
      map_smul' := by
        intro s x
        change ρ e (s • x) = s • ρ e x
        rw [Algebra.smul_def,Algebra.smul_def]
        exact fixed_left G (hinv s) e x }
  let V := (LinearMap.range (Algebra.linearMap S A)).comap p
  have hV : below W m ≤ V.restrictScalars k := by
    apply iSup_le
    intro i
    refine iSup_le fun hi x hx => ?_
    exact hc i (by have := Finset.mem_range.mp hi; omega) (ρ e x) ⟨G.pow _ e _ hx,inv x⟩
  have htop := iSup_le (low_span h S hc V hV)
  rw [G.total] at htop
  intro r
  obtain ⟨s,hs⟩ := htop (Submodule.mem_top (x:=algebraMap R A r))
  change algebraMap R A s.val = ρ e (algebraMap R A r) at hs
  rw [hinv r e,he,one_smul] at hs
  exact ⟨s,hinj hs⟩

/-- The positive-degree relation supplies a finite spanning set over the
subalgebra generated in bounded degrees. Its invariant projection spans the
whole fixed subalgebra. -/
theorem finite_by_invariants (G : Generated ρ δ W) {m : ℕ}
    (h : W ^ (m+1) ≤ slice ρ W (m+1))
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A))
    (hinv : ∀ r, algebraMap R A r ∈ invSpace ρ)
    (hall : ∀ x ∈ invSpace ρ, ∃ r : R, algebraMap R A r = x) :
    Algebra.FiniteType k R ∧ Module.Finite R A := by
  let S := boundedInvariants ρ W R (m+1)
  have : Algebra.FiniteType k S := bounded_finite R G hinj (m+1)
  have hc : ∀ i ≤ m+1, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x :=
    bounded_lift R hall (m+1)
  have : Module.Finite S A := low_finite G h S hc
  exact ⟨Algebra.FiniteType.of_surjective S.val (invariants_low G h R hinj hinv S hc),
    Module.Finite.of_restrictScalars_finite S R A⟩

end Divisibility.InvariantHomology
