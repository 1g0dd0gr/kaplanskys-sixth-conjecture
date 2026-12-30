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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionCartesian
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionRigidity
public import LeanK6.Moduli.UniversalCurve.Components.PointedMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace ProjectionUnique

variable {m : ℕ} (hm : 2 ≤ m) (rigid : ProjectionUnique hm)
include rigid

theorem compatible_iff {S T : SchemeOver} (U : Pointed m S) (V : Pointed m T)
    (w : S ⟶ T) (a : U.A ⟶ V.A) (g : a ≫ V.p = U.p ≫ w)
    (l : ∀ i, U.s i ≫ a = w ≫ V.s i) :
    U.axes.Compatible V.axes a ↔ IsPullback U.p a w V.p := by
  refine ⟨fun h => Pointed.Map.cartesian hm ⟨a,g,l,h⟩,?_⟩
  intro b
  apply (Contraction.System.compatible_universal U.axes V.axes hm a).mpr
  exact (cartesian_eq hm rigid U.isSection (U.base hm) (U.total hm) (U.cartesian hm) (U.marked hm)
    (V.base hm) (V.total hm) (V.cartesian hm) (V.marked hm) w a b l).2

theorem pointed_cartesian {S T : SchemeOver} (U : Pointed m S) (V : Pointed m T)
    (w : S ⟶ T) :
    U.base hm = w ≫ V.base hm ↔
      ∃! a : U.A ⟶ V.A, IsPullback U.p a w V.p ∧ ∀ i, U.s i ≫ a = w ≫ V.s i :=
  cartesian_iff hm rigid U.isSection (U.base hm) (U.total hm) (U.cartesian hm) (U.marked hm)
    V.isSection (V.base hm) (V.total hm) (V.cartesian hm) (V.marked hm) w

theorem pointed_iso {S : SchemeOver} (U V : Pointed m S) :
    U.base hm = V.base hm ↔
      ∃! e : U.A ≅ V.A, e.hom ≫ V.p = U.p ∧ ∀ i, U.s i ≫ e.hom = V.s i :=
  iso_iff hm rigid U.isSection (U.base hm) (U.total hm) (U.cartesian hm) (U.marked hm)
    V.isSection (V.base hm) (V.total hm) (V.cartesian hm) (V.marked hm)

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
