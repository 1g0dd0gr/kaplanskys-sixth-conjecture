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

public import LeanK6.Moduli.Stacks.Uniformization.Rebase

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


namespace Presentation
variable {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {F G : A.Orb ⥤ B.Orb}

def connector (φ : P.StackLift Q F) : root Q ⟶ F.obj (root P) :=
  run Q (φ.map.map (seed P).lift) ≫ φ.square.arrows.app (seed P)

theorem mark_map (h : Charted F) (φ : P.StackLift Q F) (u : P.model.space) :
    (lift h (connector φ)).map (mark P u) = mark Q (φ.map.map u) := by
  rw [mark,apply_lift,mark]
  let f := Point.edge (seed P) ⟨u⟩ 1
  have a := φ.square.arrows.naturality f
  have t : run Q (φ.map.map (seed P).lift) ≫ Q.map.map ((Point.map φ.map).map f) =
      run Q (φ.map.map u) := by
    erw [natural_run]
    have k : Point.label ((Point.map φ.map).map f) = 1 := map_one φ.map.hom
    rw [k,map_one]
    exact Category.id_comp _
  erw [connector,Category.assoc,← a,← Category.assoc,t]
  exact add_jump _ _ (φ.square.jump ⟨u⟩)

theorem analytic (D : Presents P) (H : Presents Q) (h : Charted F) (φ : P.StackLift Q F) :
    (geometry D).Holomorphic (geometry H) F := by
  refine ⟨h,connector φ,?_⟩
  have m (u : P.model.space) :
      (lift h (connector φ)).map (identify D u) = identify H (φ.map.map u) := mark_map h φ u
  intro u
  obtain ⟨u,rfl⟩ := (identify D).surjective u
  obtain ⟨ψ,d,o,k⟩ := φ.hol u
  refine ⟨ψ,d,o,?_⟩
  filter_upwards [k] with z e
  erw [chart D,m,m,chart H,e]

theorem along (D : Presents P) (H : Presents Q)
    (E : LocalSystem B.Orb) (ss : E.Semisimple) (c : E.H)
    (f : Charted F) (g : Charted G) (φ : P.StackLift Q F) (ψ : P.StackLift Q G)
    (α : F ⟶ G) {x y : A.Orb} (p : x ⟶ y) :
    (H.canonical.lift E ss c).val _ _ (G.map p) =
    E.parallel (α.app x) ((H.canonical.lift E ss c).val _ _ (F.map p)) := by
  rw [lift_eq H]
  exact Geometry.along_period (analytic D H f φ) (analytic D H g ψ) α E ss c p

end Presentation

end LeanK6.Divisibility.Uniformization
end

