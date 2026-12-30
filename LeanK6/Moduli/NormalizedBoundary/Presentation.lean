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

public import LeanK6.Moduli.NormalizedBoundary.Affine
public import LeanK6.Moduli.NormalizedBoundary.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 95000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

omit [Fact (2 ≤ m)] [NeZero r] in
theorem finite_projection (m r : ℕ) (i : TreeIndex m) :
    (projection m r i).unop.hom.toRingHom.Finite :=
  Slice.normalization_finite (tree i) r

structure Presentation (W : Ambient m r S) where
  chart : Local m r S
  arrow : Section.single (A:=roots m r) chart ⟶ W

namespace Presentation
variable {W : Ambient m r S}

def points (P : Presentation W) (f : T ⟶ S) :
    OverChart (P.chart.pull f) ≃ Fiber (W.restrict f) :=
  (affinePoints (P.chart.pull f)).trans (Fiber.change (P.arrow.restrict f))

theorem natural (P : Presentation W) (f : T ⟶ S)
    (g : OverChart (P.chart.pull f)) (u : U ⟶ T) :
    P.points (u ≫ f) (pullOver g u) = (P.points f g).pull u :=
  congrArg (Fiber.change ((P.arrow.restrict f).restrict u))
    (affinePoints_pull (P.chart.pull f) g u)

theorem finite (P : Presentation W) :
    (projection m r P.chart.index).unop.hom.toRingHom.Finite :=
  finite_projection m r P.chart.index

end Presentation

def presentationAt (W : Ambient m r S) (f : T ⟶ S) (h : W.domain f) :
    Presentation (W.restrict f) := ⟨W.obj f h,W.localMap f h⟩

theorem presented_locally (W : Ambient m r S) :
    ∃ R : Sieve S, R ∈ etaleTopology S ∧
      ∀ {T : Site} (f : T ⟶ S), R f → Nonempty (Presentation (W.restrict f)) :=
  ⟨W.domain,W.cover,fun f hf => ⟨presentationAt W f hf⟩⟩

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
