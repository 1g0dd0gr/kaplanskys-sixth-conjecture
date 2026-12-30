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

public import LeanK6.SphereIntegrality.Arithmetic.Irreducible
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

@[expose] public section

/-! # A basis of group elements in the full matrix algebra

Irreducibility for the group implies simplicity for the algebra it
generates. Schur's lemma and Jacobson density turn that algebra into the
full algebra of endomorphisms. A basis can then be chosen among the
original group elements. -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Bridge.TraceMatrices
open Module Constituent Constituent.Extension
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 130000

universe u
variable {K : Type*} [Field K] [IsAlgClosed K] {C : Type u} [Group C]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (θ : C →* End K V)

theorem spans_all (i : Irreducible θ) : Submodule.span K (Set.range θ) = ⊤ := by
  let A := Algebra.adjoin K (Set.range θ)
  have inc (g : C) : θ g ∈ A := Algebra.subset_adjoin (Set.mem_range_self g)
  letI : IsScalarTower K A V :=
    ⟨fun _ _ _ => rfl⟩
  letI : IsSimpleModule A V := by
    rw [isSimpleModule_iff]
    constructor
    intro W
    by_cases z : W = ⊥
    · exact Or.inl z
    right
    have stable : Stable θ (W.restrictScalars K) := by
      intro g x hx
      exact W.smul_mem (⟨θ g, inc g⟩ : A) hx
    apply Submodule.restrictScalars_injective K A V
    apply i _ stable
    exact fun e => z (Submodule.restrictScalars_injective K A V e)
  have scalar : Function.Surjective (algebraMap K (End A V)) := by
    intro T
    obtain ⟨z, hz⟩ := schur_scalar i (T.restrictScalars K)
      (fun g x => T.map_smul (⟨θ g, inc g⟩ : A) x)
    exact ⟨z, LinearMap.ext fun x => (LinearMap.congr_fun hz x).symm⟩
  haveI : Module.Finite (End A V) V := Module.Finite.of_restrictScalars_finite K _ V
  have all : A.toSubmodule = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A)
      (LinearMap.extendScalarsOfSurjective scalar f)
    have e : (a : End K V) = f := LinearMap.ext fun v => LinearMap.congr_fun ha v
    exact e ▸ (show (a : End K V) ∈ A.toSubmodule from a.property)
  unfold A at all
  rw [Algebra.adjoin_eq_span] at all
  change Submodule.span K (Submonoid.closure (MonoidHom.mrange θ : Set (End K V)) : Set (End K V)) = ⊤ at all
  rw [Submonoid.closure_eq] at all
  exact all

structure Plate where
  I : Type u
  [fi : Fintype I]
  a : I → C
  b : Basis I K (End K V)
  hit : ∀ i, θ (a i) = b i
  irr : Irreducible θ

attribute [instance] Plate.fi

theorem plate (simple : Irreducible θ) : Nonempty (Plate θ) := by
  obtain ⟨I,a,_,s,l⟩ := exists_linearIndependent' K θ
  rw [spans_all θ simple] at s
  let b := Basis.mk l s.ge
  letI : Finite I := Module.Finite.finite_basis b
  letI := Fintype.ofFinite I
  exact ⟨⟨I,a,b,fun i => (Basis.mk_apply l s.ge i).symm,simple⟩⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Bridge.TraceMatrices
end
