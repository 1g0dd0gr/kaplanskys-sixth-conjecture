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

public import LeanK6.SphereIntegrality.Arithmetic.ProjectiveForm
public import LeanK6.SphereIntegrality.Arithmetic.TraceLattice
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import LeanK6.ColoredSpheres.RelativeHomology.Lattice

@[expose] public section

/-! # Assembling the lattices of the simple constituents

A finite subcollection of simple invariant subspaces spans the complex
fiber. Taking the sum of the images of their integral forms gives one
finitely generated additive subgroup preserved by all group elements
and their inverses. The individual number fields can differ.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 150000

variable {G : Type} [Group G] {V : Type*} [AddCommGroup V]
section
variable {K : Type*} [Field K] [Module K V]
    [FiniteDimensional K V] {τ : G →* End K V}

theorem invariant_lattice_of_simple (semi : (ordinary τ).SplitAction)
    (latt : ∀ w : Simple τ, ∃ S : Submodule ℤ w.W,
      S.FG ∧ Submodule.span K (S : Set w.W) = ⊤ ∧ ∀ g : G, Set.BijOn (w.act g) S S) :
    ∃ S : Submodule ℤ V, S.FG ∧ Submodule.span K (S : Set V) = ⊤ ∧
      ∀ g : G, Set.BijOn (τ g) S S := by
  choose S fg span inv using latt
  let R (w : Simple τ) := (S w).map (w.W.subtype.restrictScalars ℤ)
  have h : IsCompactElement (⊤ : Submodule K V) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s, hs⟩ := h.exists_finset_of_le_iSup (fun w : Simple τ => w.W)
    (le_of_eq (spans semi).symm)
  let L := ⨆ w ∈ s, R w
  refine ⟨L, Submodule.fg_biSup s R (fun i _ => (fg i).map _), ?_, ?_⟩
  · apply eq_top_iff.mpr
    refine hs.trans (iSup_le fun w => iSup_le fun hw => ?_)
    have incl : w.W.subtype '' (S w : Set w.W) ⊆ (L : Set V) := by
      rintro _ ⟨v,hv,rfl⟩
      exact (le_iSup₂ (f := fun j (_ : j ∈ s) => R j) w hw)
        (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
    have top := Submodule.span_mono (R := K) incl
    rw [← Submodule.map_span, span, Submodule.map_top, Submodule.range_subtype] at top
    exact top
  · intro g
    let f := (τ g).restrictScalars ℤ
    have each (w : Simple τ) : (R w).map f = R w := by
      ext x
      constructor
      · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
        exact Submodule.mem_map.mpr ⟨w.act g t,(inv w g).mapsTo ht,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨z,hz,rfl⟩ := (inv w g).surjOn ht
        exact Submodule.mem_map.mpr ⟨z.val,Submodule.mem_map.mpr ⟨z,hz,rfl⟩,rfl⟩
    have hL : L.map f = L := by simp only [L, Submodule.map_iSup, each]
    have inj := ((Module.End.isUnit_iff _).mp ((Group.isUnit g).map τ)).injective
    exact ⟨fun _ hx => hL ▸ (Submodule.mem_map_of_mem (f := f) hx),
      fun _ _ _ _ he => inj he, fun y hy => (show y ∈ L.map f by rwa [hL])⟩

theorem unit_of_section {W : Type*} [AddCommGroup W] [Module K W] (U : End K W)
    (g : G) (form : StableLattice (τ g))
    (a : W →ₗ[K] V) (b : V →ₗ[K] W) (split : Function.LeftInverse b a)
    (commute : ∀ x, τ g (a x) = a (U x)) {z : K} (hz : U.HasEigenvalue z) :
    z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have ev : (τ g).HasEigenvalue z := by
    refine End.hasEigenvalue_of_hasEigenvector (x := a x)
      ⟨End.mem_eigenspace_iff.mpr ?_, fun e => hx.2 (split.injective (e.trans (map_zero a).symm))⟩
    rw [commute, hx.apply_eq_smul, map_smul]
  apply form.matrix_units (finBasis K V)
  rwa [LinearMap.charpoly_toMatrix, ← End.hasEigenvalue_iff_isRoot_charpoly]

end

variable [Module ℂ V] [FiniteDimensional ℂ V] {τ : G →* End ℂ V}

theorem invariant_lattice_of_forms (semi : (ordinary τ).SplitAction)
    (form : ∀ w : Simple τ, Common.ProjectiveForm w.act) :
    ∃ S : Submodule ℤ V, S.FG ∧ Submodule.span ℂ (S : Set V) = ⊤ ∧
      ∀ g : G, Set.BijOn (τ g) S S :=
  invariant_lattice_of_simple semi (fun w => (form w).integer.lattice w.act)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
