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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Coordinate
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCohomology

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

open Polynomial
open scoped TensorProduct

variable {l : U →ₐ[R] W} {r : V →ₐ[R] W}

theorem RationalTreeCover.acyclic {K : Type} [Field K] {A B D : Type}
    [CommRing A] [CommRing B] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K D]
    {j : A →ₐ[K] D} {k : B →ₐ[K] D} (H : RationalTreeCover j k) : Acyclic j k :=
  TwoOpens.Assembled.acyclic (fun _ h => LineCover.acyclic h) H

theorem TreeProjection.acyclic (h : TreeProjection l r) (s : V →ₐ[R] R) :
    Acyclic l r := by
  obtain ⟨⟨x, y, e, hu, hv, hl, hr⟩, hK⟩ := h
  exact acyclic_of_coordinate_pair s x y e hu hv hl hr fun K _ _ _ => (hK K).acyclic

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
