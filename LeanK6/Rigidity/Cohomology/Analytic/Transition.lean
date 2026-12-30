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

public import LeanK6.Rigidity.Cohomology.Analytic.Localize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
On an overlap of affine opens, pass to a principal open of the first
chart mapping into the second. The change of coordinates is induced
by a ring homomorphism on this localization, hence acts continuously
on complex points.
-/

noncomputable section

namespace AnalyticPoints
open AlgebraicGeometry CategoryTheory LeanK6.SphereDescent Topology

set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 2800
set_option maxRecDepth 5000

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {Z : Scheme.{0}} {π : Z ⟶ affine ℂ}

theorem principal_of_basicOpen {a : A} {x : Character A}
    (h : affineMap x (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen a) :
    x ∈ principal a := by
  intro hz
  apply h
  change x a ∈ (IsLocalRing.closedPoint ℂ).asIdeal
  rw [hz]
  exact Ideal.zero_mem _

theorem awayMap_range (a : A) : Set.range (awayMap a) =
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range _ a

namespace Chart

variable (C : Chart π A) (D : Chart π B)

theorem common_principal (x : Character A) (hx : C.param x ∈ Set.range D.param) :
    ∃ a : A, x ∈ principal a ∧ Set.range (awayMap a ≫ C.ι) ⊆ Set.range D.ι := by
  have := D.immersion
  let U := C.ι ⁻¹' Set.range D.ι
  have op : IsOpen U := D.ι.isOpenEmbedding.isOpen_range.preimage C.ι.continuous
  have e : affineMap x (IsLocalRing.closedPoint ℂ) ∈ U := (D.param_range _).mp hx
  obtain ⟨_, ⟨a, rfl⟩, ha, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp op _ e
  refine ⟨a, principal_of_basicOpen ha, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht : awayMap a t ∈ PrimeSpectrum.basicOpen a := by
    change awayMap a t ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
    rw [← awayMap_range]
    exact Set.mem_range_self _
  exact sub ht

theorem local_change (x : Character A) (hx : C.param x ∈ Set.range D.param) :
    ∃ a : A, x ∈ principal a ∧ ∃ g : ↥(principal a) → Character B,
      Continuous g ∧ ∀ z, D.param (g z) = C.param z.val := by
  have := D.immersion
  obtain ⟨a, ha, r⟩ := C.common_principal D x hx
  let w := IsOpenImmersion.lift D.ι (awayMap a ≫ C.ι) r
  have e : w ≫ D.ι = awayMap a ≫ C.ι := IsOpenImmersion.lift_fac _ _ _
  have base' : w ≫ base B = base (Localization.Away a) := by
    rw [← D.over, ← Category.assoc, e, Category.assoc, C.over, awayMap_base]
  obtain ⟨g, hg⟩ := affineMap_surjective w base'
  refine ⟨a, ha, fun z => (localChar a z).comp g, (continuous_precomp g).comp
    (continuous_localChar a), ?_⟩
  intro z
  apply Subtype.ext
  change affineMap ((localChar a z).comp g) ≫ D.ι = affineMap z.val ≫ C.ι
  rw [affineMap_comp, hg, Category.assoc, e, ← Category.assoc, localChar_comp]

theorem open_overlap (U : Set (Character B)) (op : IsOpen U) :
    IsOpen (C.param ⁻¹' (D.param '' U)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hy, h⟩
  obtain ⟨a, ha, g, hg, he⟩ := C.local_change D x ⟨y, h⟩
  let z : ↥(principal a) := ⟨x, ha⟩
  have eq : g z = y := D.param_injective ((he z).trans h.symm)
  have hz : z ∈ g ⁻¹' U := show g z ∈ U by rwa [eq]
  have op' := (principal_open a).isOpenMap_subtypeVal _ (op.preimage hg)
  refine Filter.mem_of_superset (op'.mem_nhds (show x ∈ _ from ⟨z, hz, rfl⟩)) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨g u, hu, he u⟩

end Chart
end AnalyticPoints
