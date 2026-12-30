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

public import LeanK6.Moduli.Stacks.NormalAction.Mapping
public import LeanK6.Moduli.Stacks.Uniformization.Comparison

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


namespace Display
variable {X Y : Manifold} {A B : Orbifold.Atlas} (R : Display X A) (S : Display Y B)

open LeanK6.Divisibility.NormalAction.Manifold
variable (f : Cover.Map X.M Y.M) (k : X.K.Hol Y.K f.map)
    {F : A.Orb ⥤ B.Orb} (α : R.forget ⋙ F ⟶ Point.map f ⋙ S.forget)

def overChart :
    R.toAtlas ⋙ F ⟶ (morphism f k).induced ⋙ S.toAtlas where
  app x := α.app ((Action.labels X.M).obj x)
  naturality := by
    intro x y p
    have e : (Action.labels Y.M).map ((morphism f k).induced.map p) =
        (Point.map f).map ((Action.labels X.M).map p) :=
      Action.label_map f _ p
    rw [Functor.comp_map,Functor.comp_map]
    unfold toAtlas
    rw [Functor.comp_map,Functor.comp_map,e]
    exact α.naturality ((Action.labels X.M).map p)

variable (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H) (t : (E.pull F).Semisimple)

theorem pull_forms :
    (hol f k).pull (E.pull S.toAtlas) (Y.normal.omega _
      (S.admissible.semisimple E s) (E.pullH S.toAtlas a)) =
    X.normal.push (E.forward (R.overChart S f k α))
      (X.normal.omega _ (R.admissible.semisimple _ t) ((E.pull F).pullH R.toAtlas (E.pullH F a))) := by
  rw [(hol f k).local_restriction]
  exact congrArg Subtype.val ((hol f k).analytic.comparison_reverse R.toAtlas S.toAtlas F
    (R.overChart S f k α) E (S.admissible.semisimple E s) a (R.admissible.semisimple _ t))

theorem pull_point (p : X.atlas.Orb) (v : X.E) :
    Y.normal.omega (E.pull S.toAtlas) (S.admissible.semisimple E s)
      (E.pullH S.toAtlas a) ((morphism f k).induced.obj p)
      (BoundaryRigidity.Tangent.direction (s:=X.metric) (t:=Y.metric) k (X.pt p).lift v) =
    E.parallel ((R.overChart S f k α).app p)
      (X.normal.omega _ (R.admissible.semisimple _ t)
        ((E.pull F).pullH R.toAtlas (E.pullH F a)) p v) := by
  rw [← Manifold.tangent f k]
  exact DFunLike.congr_fun (congrFun (R.pull_forms S f k α E s a t) p) v

end Display

end LeanK6.Divisibility.NormalAction
end

