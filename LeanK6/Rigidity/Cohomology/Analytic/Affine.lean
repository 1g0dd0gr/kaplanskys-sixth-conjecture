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

public import LeanK6.Rigidity.Cohomology.Analytic.Topology
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
For an affine complex scheme, the affine chart topology on complex
points agrees with the topology of pointwise convergence on algebra
homomorphisms. The identification commutes with affine open immersions.
-/

noncomputable section
namespace AnalyticPoints

open LeanK6.SphereDescent AlgebraicGeometry CategoryTheory Topology

set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 98000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 5000

variable (A : Type) [CommRing A] [Algebra ℂ A]

def whole : Chart (base A) A := ⟨𝟙 _, inferInstance, Category.id_comp _⟩

theorem whole_surjective : Function.Surjective (whole A).param := by
  intro u
  exact ((whole A).param_range u).mpr ⟨_, rfl⟩

def characterHomeo : Character A ≃ₜ Point (base A) :=
  (whole A).param_embedding.isLocalHomeomorph.toHomeomorphOfBijective
    ⟨(whole A).param_injective, whole_surjective A⟩

theorem characterHomeo_val (x : Character A) :
    (characterHomeo A x).val = affineMap x := Category.comp_id _

variable {A} {Z : Scheme.{0}} {π : Z ⟶ affine ℂ} (C : Chart π A)

def Chart.onPoints : C(Point (base A), Point π) :=
  ⟨C.param ∘ (characterHomeo A).symm, C.param_continuous.comp (characterHomeo A).symm.continuous⟩

theorem Chart.onPoints_open : IsOpenEmbedding C.onPoints :=
  C.param_embedding.comp (characterHomeo A).symm.isOpenEmbedding

theorem Chart.onPoints_square (x : Character A) :
    C.onPoints (characterHomeo A x) = C.param x :=
  congrArg C.param ((characterHomeo A).symm_apply_apply x)

theorem Chart.onPoints_val (u : Point (base A)) :
    (C.onPoints u).val = u.val ≫ C.ι := by
  obtain ⟨x, rfl⟩ := (characterHomeo A).surjective u
  rw [C.onPoints_square, characterHomeo_val]
  rfl

end AnalyticPoints
