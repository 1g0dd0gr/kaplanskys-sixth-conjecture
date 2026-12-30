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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsCover
public import LeanK6.Moduli.UniversalCurve.Components.PointedChange
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionCompatibility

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

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

def ofPointed (hm : 2 ≤ m) (U : Pointed m D) (a : U.A ⟶ A) (q : IsPullback U.p a u p)
    (l : ∀ i, U.s i ≫ a = u ≫ s i) : Chart hm p s u where
  Y := U.A
  q := U.p
  a := a
  cart := q
  mark := U.s
  sec := U.isSection
  label := l
  base := U.base hm
  total := U.total hm
  model := U.cartesian hm
  marked := U.marked hm

def PointedAt (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) (u : D ⟶ B) : Prop :=
  ∃ (U : Pointed m D) (a : U.A ⟶ A), IsPullback U.p a u p ∧ ∀ i, U.s i ≫ a = u ≫ s i

theorem PointedAt.chart (hm : 2 ≤ m) (h : PointedAt p s u) : Nonempty (Chart hm p s u) := by
  obtain ⟨U,a,q,l⟩ := h
  exact ⟨ofPointed hm U a q l⟩

def Chart.pointed (c : Chart hm p s u) : Pointed m D where
  A := c.Y
  p := c.q
  s := c.mark
  isSection := c.sec
  flat := (StableFamily.of_cartesian hm c.sec c.base c.total c.model c.marked).flat
  lfp := (StableFamily.of_cartesian hm c.sec c.base c.total c.model c.marked).presentation
  proper := (StableFamily.of_cartesian hm c.sec c.base c.total c.model c.marked).proper
  axes := (Contraction.FromData.system hm).change c.model c.marked
  degree := (Contraction.FromData.system hm).change_degreeOne c.model c.marked
    (Classification.universal_degreeOne hm)

theorem chart_iff_pointed (hm : 2 ≤ m) :
    Nonempty (Chart hm p s u) ↔ PointedAt p s u :=
  ⟨fun ⟨c⟩ => ⟨c.pointed,c.a,c.cart,c.label⟩,PointedAt.chart hm⟩

theorem Covered.pointed (h : Covered hm p s) (rigid : ProjectionUnique hm) :
    ∃ C : Contraction.System p s, Classification.DegreeOne C := by
  obtain ⟨⟨x,f⟩,⟨q,l⟩,_⟩ := h.classify rigid
  exact ⟨(Contraction.FromData.system hm).change q l,
    (Contraction.FromData.system hm).change_degreeOne q l (Classification.universal_degreeOne hm)⟩

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
