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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsEquivalence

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

namespace OrdinaryFamily

variable {U V W : OrdinaryFamily hm} (rigid : ProjectionUnique hm)

def forgetMap (hm : 2 ≤ m) {T : Pointed m B} {S : Pointed m D} {u : B ⟶ D}
    (a : Pointed.Map T S u) : Map (forget hm T) (forget hm S) :=
  ⟨u,a.hom,a.cartesian hm,a.marks⟩

def liftMap {T : Pointed m B} {S : Pointed m D} (a : Map (forget hm T) (forget hm S)) :
    Pointed.Map T S a.base where
  hom := a.total
  over := a.cartesian.w.symm
  marks := a.marked
  compatible := (ProjectionUnique.compatible_iff hm rigid T S a.base a.total a.cartesian.w.symm
    a.marked).mpr a.cartesian

theorem recover_map {T : Pointed m B} {S : Pointed m D}
    (a : Map (forget hm T) (forget hm S)) :
    forgetMap hm (liftMap rigid a) = a := rfl

def enrich (U : OrdinaryFamily hm) : Pointed m U.base where
  A := U.space
  p := U.projection
  s := U.markings
  isSection := (U.stable rigid).sections
  flat := (U.stable rigid).flat
  proper := (U.stable rigid).proper
  lfp := (U.stable rigid).presentation
  axes := (U.covered.pointed rigid).choose
  degree := (U.covered.pointed rigid).choose_spec

theorem enrich_value (U : OrdinaryFamily hm) : forget hm (U.enrich rigid) = U := rfl

theorem enrich_base (U : OrdinaryFamily hm) :
    (U.enrich rigid).base hm = U.classifier rigid :=
  (forget_classifier rigid (U.enrich rigid)).1.symm

end OrdinaryFamily

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
