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

public import LeanK6.Rigidity.Cohomology.Analytic.Transition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The analytic topology on complex points. A set is open if and only if
its inverse image in every affine open is open for the topology of
pointwise evaluation on complex characters. Every affine chart is an
open embedding. This uses the localization argument on overlaps.
-/

noncomputable section

namespace AnalyticPoints
open AlgebraicGeometry CategoryTheory LeanK6.SphereDescent Topology

set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 98000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 5000

variable {Z : Scheme.{0}} {π : Z ⟶ affine ℂ}

instance pointTopology (π : Z ⟶ affine ℂ) : TopologicalSpace (Point π) where
  IsOpen s := ∀ (A : Type) [CommRing A] [Algebra ℂ A] (C : Chart π A),
    IsOpen (C.param ⁻¹' s)
  isOpen_univ := by
    intro A _ _ C
    exact isOpen_univ
  isOpen_inter s t hs ht := by
    intro A _ _ C
    exact (hs A C).inter (ht A C)
  isOpen_sUnion s hs := by
    intro A _ _ C
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht A C

theorem open_iff_affine (s : Set (Point π)) :
    IsOpen s ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (C : Chart π A),
      IsOpen (C.param ⁻¹' s) := Iff.rfl

namespace Chart

variable {A : Type} [CommRing A] [Algebra ℂ A] (C : Chart π A)

theorem param_continuous : Continuous C.param := by
  rw [continuous_def]
  exact fun s h => (open_iff_affine s).mp h A C

theorem param_open : IsOpenMap C.param := by
  intro U hU
  rw [open_iff_affine]
  intro B _ _ D
  exact D.open_overlap C U hU

theorem param_embedding : IsOpenEmbedding C.param :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap C.param_continuous
    C.param_injective C.param_open

end Chart
end AnalyticPoints
