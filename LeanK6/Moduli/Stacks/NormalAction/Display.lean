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

public import LeanK6.Moduli.Stacks.NormalAction.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


structure Display (X : Manifold) (A : Orbifold.Atlas) where
  forget : Point X.M ⥤ A.Orb
  presents : Presents (A:=A) ⟨X.M,X.metric,forget⟩

namespace Display
variable {X Y : Manifold} {A B : Orbifold.Atlas} (R : Display X A) (S : Display Y B)

abbrev test : Test A.Orb := ⟨X.M,X.metric,R.forget⟩

abbrev toAtlas : X.atlas.Orb ⥤ A.Orb := Action.labels X.M ⋙ R.forget
abbrev toAction : A.Orb ⥤ X.atlas.Orb := R.presents.sectionMap ⋙ X.test.map

theorem realize : X.test.map ⋙ R.toAtlas = R.forget := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro u v p
  simp only [Functor.comp_map,toAtlas,eqToHom_refl,Category.comp_id,Category.id_comp]
  erw [X.read]

theorem charted : Charted R.toAtlas := by
  intro x y u h
  apply (R.presents.basic ((Action.labels X.M).map u)).mpr
  exact (X.presents.basic _).mp ((Action.reconstruct X.M u).symm ▸ h)

theorem backward : Charted R.toAction := by
  intro x y u h
  exact (X.presents.basic _).mpr (R.presents.section_finish u h)

def comparison : ChartIso (R.toAction ⋙ R.toAtlas) (𝟭 A.Orb) := by
  have e := R.presents.chartCounit
  change ChartIso (R.presents.sectionMap ⋙ X.test.map ⋙ R.toAtlas) _
  rw [R.realize]
  exact e

def unit : ChartIso (R.forget ⋙ R.toAction) X.test.map where
  arrows := Functor.whiskerRight R.presents.unit X.test.map
  jump x := (X.presents.basic _).mpr (R.presents.undo_basic x)

def lift : X.test.StackLift R.test R.toAtlas where
  map := FiniteDescent.identity X.M
  hol := FiniteDescent.hol_id X.metric
  square := ChartIso.ofEq R.realize.symm

theorem admissible : X.presents.canonical.Admissible R.presents.canonical R.toAtlas :=
  X.presents.admissible_map R.presents R.charted R.lift

theorem equal (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H) :
    X.normal.canonical.lift (E.pull R.toAtlas) (R.admissible.semisimple E s) (E.pullH R.toAtlas a) =
      E.pullZ R.toAtlas (R.presents.canonical.lift E s a) := by
  rw [← X.equal]
  exact R.admissible.pull E s a

end Display

end LeanK6.Divisibility.NormalAction
end

