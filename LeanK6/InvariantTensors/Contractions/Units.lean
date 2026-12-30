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

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

/-!
# From a lattice on a larger block to units on an arbitrary block (§4.6)

A nonzero left eigenfunctional maps a spanning invariant lattice to a
nonzero finitely generated additive subgroup of the scalar field. Both the
eigenvalue and its inverse preserve that subgroup. The argument applies
to a quotient of a direct summand, in particular to blocks obtained by
padding with dual pairs.
-/

noncomputable section
namespace LeanK6.PeriodMaps
open LinearMap

variable {L E n : Type*} [Field L] [AddCommGroup E] [Module L E]
  [Fintype n] [DecidableEq n]

/-- Left eigenfunctionals, including for a nonsplit or nondiagonalizable
matrix when the specified eigenvalue belongs to the field. -/
theorem left_eigenfunctional (A : Matrix n n L) {y : L}
    (hy : A.charpoly.IsRoot y) :
    ∃ ℓ : Module.Dual L (n → L), ℓ ≠ 0 ∧ ∀ v, ℓ (A.mulVec v) = y * ℓ v := by
  let T : Module.End L (n → L) := Matrix.toLinAlgEquiv' A
  have hm : y ∈ spectrum L T := by
    rw [show T = Matrix.toLinAlgEquiv' A from rfl, AlgEquiv.spectrum_eq,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hy
  let D : Module.End L (n → L) := algebraMap L _ y - T
  have hr : range D < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro e
    have hs := range_eq_top.mp e
    exact (spectrum.mem_iff.mp hm) ((Module.End.isUnit_iff D).mpr
      ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩)
  obtain ⟨ℓ,hℓ,hk⟩ := (range D).exists_le_ker_of_lt_top hr
  refine ⟨ℓ, hℓ, fun v => ?_⟩
  have h := mem_ker.mp (hk (mem_range_self D v))
  change ℓ (y • v - A.mulVec v) = 0 at h
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h.symm

/-- A bijective restriction of the action to a finite additive lattice
suffices, even when no basis of that lattice over its number ring is given. -/
theorem unit_of_stable_lattice (S : Submodule ℤ E) (fg : S.FG)
    (spans : Submodule.span L (S : Set E) = ⊤)
    (U : Module.End L E) (stable : Set.BijOn U S S)
    (f : Module.Dual L E) (nonzero : f ≠ 0)
    (y : L) (eigen : ∀ x, f (U x) = y * f x) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  let N : Submodule ℤ L := S.map (f.restrictScalars ℤ)
  have fg' : N.FG := fg.map _
  have nt : N ≠ ⊥ := by
    intro h
    apply nonzero
    rw [← ker_eq_top, eq_top_iff, ← spans, Submodule.span_le]
    intro x hx
    have hn : f x ∈ N := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    rw [h, Submodule.mem_bot] at hn
    exact mem_ker.mpr hn
  have nz : y ≠ 0 := by
    intro h
    apply nt
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨t,_,rfl⟩ := stable.surjOn hx
    rw [Submodule.mem_bot, restrictScalars_apply, eigen, h, zero_mul]
  refine ⟨nz, isIntegral_of_smul_mem_submodule N nt fg' y ?_,
    isIntegral_of_smul_mem_submodule N nt fg' y⁻¹ ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨U x,stable.mapsTo hx,eigen x⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨t,ht,rfl⟩ := stable.surjOn hx
    refine Submodule.mem_map.mpr ⟨t,ht,?_⟩
    simp only [restrictScalars_apply, smul_eq_mul, eigen, inv_mul_cancel_left₀ nz]

/-- Arithmetic data on a padded block: only the projection must intertwine.
In particular, one does not assume that it preserves any integral form. -/
structure Padded (A : Matrix n n L) (E : Type*) [AddCommGroup E] [Module L E] where
  U : Module.End L E
  S : Submodule ℤ E
  fg : S.FG
  spans : Submodule.span L (S : Set E) = ⊤
  stable : Set.BijOn U S S
  proj : E →ₗ[L] (n → L)
  onto : Function.Surjective proj
  commute : ∀ x, proj (U x) = A.mulVec (proj x)

/-- Spectral input for the weighted-trace lemma in §5. -/
theorem unit_spectrum_of_padded {A : Matrix n n L} (p : Padded A E)
    (y : L) (hy : A.charpoly.IsRoot y) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  obtain ⟨ℓ,hℓ,he⟩ := left_eigenfunctional A hy
  apply unit_of_stable_lattice p.S p.fg p.spans p.U p.stable (ℓ.comp p.proj) _ y
  · intro x
    rw [comp_apply, p.commute, he, comp_apply]
  · intro h
    apply hℓ
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := p.onto v
    exact LinearMap.congr_fun h x

theorem integral_spectrum_of_padded {A : Matrix n n L} (p : Padded A E)
    (y : L) (hy : A.charpoly.IsRoot y) : IsIntegral ℤ y :=
  (unit_spectrum_of_padded p y hy).2.1

end LeanK6.PeriodMaps
