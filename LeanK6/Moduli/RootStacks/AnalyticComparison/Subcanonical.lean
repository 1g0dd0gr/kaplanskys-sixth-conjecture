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
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.InducedTopology

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 11000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "C₀" => CommRingCat.of ℂ
local notation "F₀" => algSpec C₀
local notation "K₀" => Scheme.fppfTopology.over (Spec C₀)

theorem restricted_subcanonical {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Limits.HasPullbacks C] [Limits.HasPullbacks D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [Limits.PreservesLimitsOfShape Limits.WalkingCospan F] (J : GrothendieckTopology D)
    [J.Subcanonical] : (F.restrictedTopology J).Subcanonical := by
  have : J.toPrecoverage.toGrothendieck.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le J.toGrothendieck_toPrecoverage_le
  have : F.IsContinuous (F.restrictedTopology J) J.toPrecoverage.toGrothendieck :=
    Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
      F (J.toPrecoverage.comap F) J.toPrecoverage le_rfl
  exact GrothendieckTopology.subcanonical_of_full_of_faithful F _ J.toPrecoverage.toGrothendieck

theorem spec_subcanonical : ((F₀).restrictedTopology (K₀)).Subcanonical := by
  have : (F₀).Full := algSpec.instFull (R:=C₀)
  have : (F₀).Faithful := algSpec.instFaithful (R:=C₀)
  have : Limits.PreservesLimitsOfShape Limits.WalkingCospan (F₀) :=
    (preservesLimitsOfSize_algSpec.{0,0} (R:=C₀)).preservesLimitsOfShape
  exact restricted_subcanonical (F₀) (K₀)

theorem etale_family_pushforward {S : Site} {R : Sieve S} (h : JointlyEtale R) :
    R.functorPushforward (F₀) ∈ (K₀) ((F₀).obj S) := by
  let I := PrimeSpectrum S.unop
  choose T f hf et cov using fun x : I => h x.asIdeal x.isPrime
  let U : I → Scheme := fun i => ((F₀).obj (T i)).left
  let g : ∀ i, U i ⟶ ((F₀).obj S).left := fun i => ((F₀).map (f i)).left
  have h1 : Presieve.ofArrows U g ∈ Scheme.fppfPrecoverage ((F₀).obj S).left := by
    refine (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr ⟨?_,?_⟩
    · intro x
      obtain ⟨q,hq,e⟩ := cov x
      exact ⟨x,(⟨q,hq⟩ : PrimeSpectrum (T x).unop),PrimeSpectrum.ext e⟩
    · intro i
      have : AlgebraicGeometry.Etale (g i) :=
        (HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)
          (φ:=((commAlgCatEquivUnder C₀).functor.map (f i).unop).right)).mpr (et i)
      exact ⟨inferInstance,inferInstance⟩
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h1)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨i⟩
  exact (R.functorPushforward (F₀)).image_mem_functorPushforward (Over.forget _)
    (R.image_mem_functorPushforward (F₀) (hf i))

theorem etale_subcanonical : etaleTopology.Subcanonical := by
  have := spec_subcanonical
  apply GrothendieckTopology.Subcanonical.of_le (K := (F₀).restrictedTopology (K₀))
  rw [etale_le_iff]
  exact fun _ _ h => Functor.mem_restrictedTopology_of_functorPushforward_mem (etale_family_pushforward h)

end LeanK6.Divisibility.Algebraic.Fibered
end
