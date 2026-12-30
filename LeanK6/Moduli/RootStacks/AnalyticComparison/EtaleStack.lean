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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleGlue
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleEvaluation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

namespace Atlas
open Pseudofunctor SiteCover

variable (A : Atlas) [A.Prestack]

theorem descent_equivalence (R : Sieve S) (h : R ∈ etaleTopology S) :
    (A.diagram.toDescentData (members R)).IsEquivalence where
  full := (fullyFaithful A h).full
  faithful := (fullyFaithful A h).faithful
  essSurj := ⟨fun D => ⟨Descent.glued D (Descent.covers h D),
    ⟨(Descent.iso D (Descent.covers h D)).symm⟩⟩⟩

theorem isStack : A.diagram.IsStack etaleTopology := by
  apply IsStack.of_isStackFor
  intro S R h
  exact ⟨A.descent_equivalence R h⟩

def stack : StackOnSite.{1,1} etaleTopology where
  F := A.diagram
  fibers := A.groupoids
  descent := A.isStack

def chartPoints : A.Obj complexPoint ≌ A.stack.space.fiber ℂ :=
  A.complexEquivalence

end Atlas

end LeanK6.Divisibility.RootComparison.Etale
end
