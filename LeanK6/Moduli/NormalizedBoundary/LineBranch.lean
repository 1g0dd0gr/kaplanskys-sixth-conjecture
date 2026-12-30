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

public import LeanK6.Moduli.NormalizedBoundary.Fixed
public import LeanK6.Moduli.NormalizedBoundary.LinePull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 65000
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

open RootAlgebra.Ratios

theorem pulled_line_iff (X : Object m r S) (f : T ⟶ S) (D : Cut m) :
    Line.zeroLocus D ((Line.restrictRoots m r f).obj ((Line.classifyAt m r S).obj X.obj)) ↔
      Equations (X.obj.restrict f) (Components.oneAt T.unop D) := by
  let u := (classify_pull m r f).hom.app X
  exact (Line.zeroLocus_map D u.map).symm.trans
    ((Weighted.oneAt D _).symm.trans (Weighted.classify_iff _ _))

theorem selected_line (X : Object m r S) (f : T ⟶ S) (D : Cut m)
    (h : X.components.pull f = Components.oneAt T.unop D) :
    Line.zeroLocus D ((Line.restrictRoots m r f).obj ((Line.classifyAt m r S).obj X.obj)) := by
  apply (pulled_line_iff X f D).mpr
  rw [← h]
  exact (X.restrict f).equation

theorem zero_of_fixed {D : Cut m} {W : Ambient m r S} (p : Fixed D W) :
    Line.zeroLocus D ((Line.classifyAt m r S).obj W) := by
  intro T f h
  exact selected_line (fixedObject p) f D (Components.pull_oneAt D f) (𝟙 T) h

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
