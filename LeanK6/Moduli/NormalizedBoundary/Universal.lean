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

public import LeanK6.Moduli.NormalizedBoundary.UniversalOpen
public import LeanK6.Moduli.NormalizedBoundary.UniversalImage
public import LeanK6.Moduli.NormalizedBoundary.UniversalIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

universe u
variable {X : StackOnSite.{1,1} etaleTopology} (F : X.F ⟶ (rootStack m r).F)
variable (C : Charts.{u} X.F)

def stack_lifts (h : C.Covers) :
    CostructuredArrow (Bicategory.postcomp X.F (forget m r)) F ≌ Discrete (C.Assignment F) :=
  C.classification X.fibers h F

theorem stack_generic (h : C.Covers) (ho : C.OpenOverlaps)
    (k : ∀ i, UniqueGenericBranch (value F (C.obj i))) :
    ∃ (L : X.F ⟶ (stack m r).F) (α : L ≫ forget m r ≅ F),
      ∀ (G : X.F ⟶ (stack m r).F) (γ : G ≫ forget m r ≅ F),
        ∃! β : G ≅ L, whiskerRightIso β (forget m r) ≪≫ α = γ :=
  Charts.unique_of_generic X.fibers h ho k

theorem stack_dominant (h : C.Covers) (ho : C.OpenOverlaps)
    (k : ∀ i, ∃ D, Dominates (value F (C.obj i)) D) :
    ∃ (L : X.F ⟶ (stack m r).F) (α : L ≫ forget m r ≅ F),
      ∀ (G : X.F ⟶ (stack m r).F) (γ : G ≫ forget m r ≅ F),
        ∃! β : G ≅ L, whiskerRightIso β (forget m r) ≪≫ α = γ :=
  Charts.unique_of_dominant X.fibers h ho k

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
