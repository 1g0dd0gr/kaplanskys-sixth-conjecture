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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.NodeReduced

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

open Windows

abbrev SlotAt := Slot (Data.Field.reconstruct d)

abbrev coordinateRing (q : SlotAt d) := Windows.Coordinate hm (Components.adapted d) q

abbrev patch (q : SlotAt d) := RelativeChart.patch (X:=spec K) hm (Components.adapted d) q

def localChart (q : SlotAt d) : space (patch hm d q) ⟶ Geometry.curve hm d :=
  RelativeChart.ι (X:=spec K) hm (Components.adapted d) q

instance local_open (q : SlotAt d) : IsOpenImmersion (localChart hm d q).left :=
  RelativeChart.isOpen (X:=spec K) hm (Components.adapted d) q

theorem at_chart (q : SlotAt d) (p : Data.Moving d) (l : IsUnit (test hm p q)) :
    ∃ a : spec K ⟶ patch hm d q,
      send a ≫ localChart hm d q =
        FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K)) (Data.Moving.point p) :=
  RelativeChart.factors (X:=spec K) hm (Components.adapted d) q (𝟙 (spec K)) p l

variable [IsAlgClosed K]

theorem chart_cover (x : (Geometry.curve hm d).left) :
    ∃ q : SlotAt d, x ∈ Set.range (localChart hm d q).left := by
  have := lft hm d
  have o : IsOpen (⋃ q, Set.range (localChart hm d q).left) :=
    isOpen_iUnion fun q => (localChart hm d q).left.isOpenMap.isOpen_range
  apply Set.mem_iUnion.mp
  apply Rational.covers (π hm d) o.isClosed_compl.isLocallyClosed
  intro u
  obtain ⟨w,rfl⟩ := (indexed hm d).surjective u
  obtain ⟨p,rfl⟩ := Quotient.exists_rep w
  obtain ⟨q,h⟩ := field_slot d hm p
  obtain ⟨a,t⟩ := at_chart hm d q p h
  exact Set.mem_iUnion.mpr ⟨q,(send a).left (IsLocalRing.closedPoint K),
    congrArg (fun f : space (spec K) ⟶ Geometry.curve hm d =>
      f.left (IsLocalRing.closedPoint K)) (t.trans (indexed_apply _ _ _).symm)⟩

def atlas : (Geometry.curve hm d).left.AffineOpenCover where
  I₀ := SlotAt d
  X q := CommRingCat.of (coordinateRing hm d q)
  f q := (localChart hm d q).left
  idx x := (chart_cover hm d x).choose
  covers x := (chart_cover hm d x).choose_spec

theorem reduced : AlgebraicGeometry.IsReduced (Geometry.curve hm d).left := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ (atlas hm d).openCover).mpr
  intro q
  exact (affine_isReduced_iff (CommRingCat.of (coordinateRing hm d q))).mpr
    (model_reduced d hm q)

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
