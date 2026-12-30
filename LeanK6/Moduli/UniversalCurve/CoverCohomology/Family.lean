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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionIndependence
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCharted
public import LeanK6.Moduli.UniversalCurve.StableFamilies.DegreeOne

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

namespace Contraction


open LeanK6.Divisibility.Algebraic
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered
open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

open AlgebraicGeometry

namespace TreeAtlas

variable (G : TreeAtlas p s) (hm : 2 ≤ m)

def Fibers : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] (t : space (spec K) ⟶ B),
    ∃ L : TestLines p t m, G.Charted L

theorem degree_one (h : G.Fibers) : Classification.DegreeOne G.geometric.system := by
  intro K _ _ _ t
  obtain ⟨L,k⟩ := h K t
  exact ⟨L,k.splits⟩

def classifier : B ⟶ Models.M m := G.comparison.classifier hm

theorem classifier_eq (H : TreeAtlas p s)
    (k : G.geometric.CommonRefinement H.geometric (𝟙 A)) :
    G.classifier hm = H.classifier hm :=
  Geometric.classifier_eq hm k

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : G.Fibers)

def pullbackIso : A ≅ Pull.curve hm (G.classifier hm) :=
  Classification.identify G.geometric.system hm (G.degree_one h)

theorem over_base :
    (G.pullbackIso hm h).hom ≫ Pull.π hm (G.classifier hm) = p :=
  Classification.identify_over G.geometric.system hm (G.degree_one h)

theorem sections (sec : ∀ i, s i ≫ p = 𝟙 B) (i : Option (Fin m)) :
    s i ≫ (G.pullbackIso hm h).hom = Pull.mark hm (G.classifier hm) i :=
  Classification.identify_marks G.geometric.system hm (G.degree_one h) sec i

include h in
theorem classified (sec : ∀ i, s i ≫ p = 𝟙 B) :
    ∃ (f : B ⟶ Models.M m) (e : A ≅ Pull.curve hm f),
      e.hom ≫ Pull.π hm f = p ∧
      (∀ i, s i ≫ e.hom = Pull.mark hm f i) ∧
      ∀ H : TreeAtlas p s, G.geometric.CommonRefinement H.geometric (𝟙 A) →
        H.classifier hm = f :=
  ⟨G.classifier hm, G.pullbackIso hm h, G.over_base hm h, G.sections hm h sec,
    fun H k => (G.classifier_eq hm H k).symm⟩

end TreeAtlas

end Contraction
end LeanK6.Divisibility.RootAlgebra.Ratios
end
