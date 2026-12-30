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

public import LeanK6.Moduli.Stacks.NormalAction.Rebase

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


namespace Manifold
variable (X : Manifold)

variable {X} {Y : Manifold} {F G : X.atlas.Orb ⥤ Y.atlas.Orb}
    (f : X.test.StackLift Y.test F)

theorem carries {u v : Point X.M} {w : Point Y.M} (e : (Point.map f.map).obj v = w) :
    ∃ a : Y.atlas.point (F.obj (X.test.map.obj v)) ⟶ Y.atlas.point (Y.test.map.obj w),
      F.map (X.test.map.map (Point.edge u v 1)) ≫ Y.atlas.jump a =
        inv (f.square.arrows.app u) ≫
          Y.test.map.map (Point.edge ((Point.map f.map).obj u) w 1) := by
  subst w
  obtain ⟨a,k⟩ := vertical_inv (f.square.jump v)
  refine ⟨a,?_⟩
  apply (cancel_epi (f.square.arrows.app u)).mp
  let p := Point.edge u v 1
  have m : (Point.map f.map).map p = Point.edge _ _ 1 := map_one f.map.hom
  erw [← k,IsIso.hom_inv_id_assoc,← Category.assoc,← f.square.arrows.naturality p]
  change (Y.test.map.map ((Point.map f.map).map p) ≫ f.square.arrows.app v) ≫
    Groupoid.inv (f.square.arrows.app v) = _
  rw [Category.assoc,Groupoid.comp_inv,Category.comp_id,m]

theorem analytic (c : Charted F) (f : X.test.StackLift Y.test F) :
    X.normal.Analytic Y.normal F := by
  refine ⟨c,fun x => ?_⟩
  let u := X.pt x
  let v := (Point.map f.map).obj u
  obtain ⟨φ,d,k,j⟩ := f.hol u.lift
  refine ⟨Y.test.map.obj v,inv (f.square.arrows.app u),φ,k,d,?_⟩
  have t : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [k] using d.continuousAt.tendsto
  filter_upwards [j,X.agrees (X.atlas.point x),t.eventually (Y.agrees ⟨v.lift⟩)] with z h r s
  rw [X.leg_eq,Y.leg_eq]
  apply carries f
  change (⟨f.map.map (X.normal.c (X.atlas.point x) z).val⟩ : Point Y.M) =
    ⟨(Y.normal.c ⟨v.lift⟩ (φ z)).val⟩
  rw [r,s]
  exact congrArg Point.mk h

variable (h : Charted F) (k : Charted G) (g : X.test.StackLift Y.test G) (α : F ⟶ G)
    (E : LocalSystem Y.atlas.Orb) (s : E.Semisimple) (a : E.H)
include f g h k

theorem transport {x y : X.atlas.Orb} (p : x ⟶ y) :
    (Y.normal.canonical.lift E s a).val _ _ (G.map p) =
      E.parallel (α.app x) ((Y.normal.canonical.lift E s a).val _ _ (F.map p)) := by
  have t := ((origins X.atlas).cover X.normal).transport ((origins Y.atlas).cover Y.normal) h k
    ((analytic h f).realizes _ _) ((analytic k g).realizes _ _) α E s a
  exact congrArg (fun w => w.val _ _ p) t

end Manifold

end LeanK6.Divisibility.NormalAction
end

