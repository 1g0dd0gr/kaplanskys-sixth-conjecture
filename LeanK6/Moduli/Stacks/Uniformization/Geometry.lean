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

public import LeanK6.Moduli.Stacks.Uniformization.Lift
public import LeanK6.Moduli.Stacks.Uniformization.PathForms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

structure Geometry (A : Orbifold.Atlas) where
  base : A.Orb
  connected : Reaches base
  metric : ClosedHermitianForm (base ⟶ base) (Sheet base)

namespace Geometry
variable (X : Geometry A) (Y : Geometry B)

def cover : Model (universal X.base) := ⟨X.metric,inferInstance⟩

def coord : Test A.Orb := test X.cover

theorem presents : Presents X.coord := Uniformization.presents _ X.connected

def canonical : Representatives A.Orb := X.presents.canonical

def Holomorphic (F : A.Orb ⥤ B.Orb) : Prop :=
  ∃ (h : Charted F) (t : Y.base ⟶ F.obj X.base), X.metric.Hol Y.metric (lift h t).map

variable {X Y} {F G : A.Orb ⥤ B.Orb}

theorem Holomorphic.charted (f : X.Holomorphic Y F) : Charted F := f.choose

def Holomorphic.asLift (f : X.Holomorphic Y F) : X.coord.StackLift Y.coord F :=
  stackLift (s:=X.cover) (r:=Y.cover) f.choose f.choose_spec.choose f.choose_spec.choose_spec

theorem Holomorphic.admissible (f : X.Holomorphic Y F) :
    X.canonical.Admissible Y.canonical F :=
  X.presents.admissible_map Y.presents f.charted f.asLift

variable (f : X.Holomorphic Y F) (g : X.Holomorphic Y G)
    (α : F ⟶ G) (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H)
include f g

theorem transport :
    E.pullZ G (Y.canonical.lift E s a) =
      (E.forward α).pushZ (E.pullZ F (Y.canonical.lift E s a)) := by
  rw [show Y.canonical.lift E s a = _ from Single.equal Y.presents E s a]
  exact (Single.decompose X.presents).transport (Single.decompose Y.presents) f.charted g.charted
    (Single.realizes f.asLift) (Single.realizes g.asLift) α E s a

theorem along_period {x y : A.Orb} (p : x ⟶ y) :
    (Y.canonical.lift E s a).val _ _ (G.map p) =
      E.parallel (α.app x) ((Y.canonical.lift E s a).val _ _ (F.map p)) :=
  congrArg (fun w => w.val _ _ p) (transport f g α E s a)

theorem along_chart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : C(V,A.Obj)} {z : V} (u : ChartLift A X.coord ξ z) (v : V) :
    ((chart (A:=A) ξ).map G).form E (Y.canonical.lift E s a) z v =
      E.parallel (α.app (A.vertex (ξ z)))
        (((chart (A:=A) ξ).map F).form E (Y.canonical.lift E s a) z v) := by
  rw [show Y.canonical.lift E s a = _ from Single.equal Y.presents E s a]
  exact (Single.decompose X.presents).along (Single.decompose Y.presents) f.charted g.charted
    (Single.realizes f.asLift) (Single.realizes g.asLift) α E s a (i:=()) u v

end Geometry

end LeanK6.Divisibility.Uniformization
end

