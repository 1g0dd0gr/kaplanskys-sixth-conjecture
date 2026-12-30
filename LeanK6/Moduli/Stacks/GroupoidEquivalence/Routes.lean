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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Shifts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

namespace Windows
variable {P} (W : P.Windows) {i j : M.space}

variable [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space] (o : M.space)

def route (x y : P.X) (g : M.group) : P.pt x ⟶ P.pt y :=
  W.straight o x (P.atSpace (g • P.over y)) ≫ P.cross (P.over_space (g • P.over y)).symm

theorem route_via (x : P.X) {g : M.group} (e : g • P.over z = P.over y) :
    W.route o x z g = W.straight o x y ≫ P.cross e := by
  rw [route,← W.straight_comp o x y, W.straight_same o (e.symm.trans (P.over_space _).symm),
    Category.assoc,P.connect_cross _ _ e]

theorem route_change {g : M.group} (e : g • P.over y = P.over x) :
    W.route o x y g = P.cross e := by
  rw [W.route_via o x e,W.straight_self,Category.id_comp]

theorem route_jump (f : P.base x ⟶ P.base y) :
    W.route o x y (P.tag f) = A.jump f := by
  rw [W.route_change o (P.tag_smul f),cross]
  exact congrArg A.jump (P.tag_injective (P.tag_change _))

theorem route_one (x y : P.X) : W.route o x y 1 = W.straight o x y := by
  rw [W.route_via o x (one_smul M.group (P.over y)),P.cross_one,Category.comp_id]

theorem route_arc (p : Path x y) : W.route o x y 1 = P.arc p :=
  (W.route_one o x y).trans (W.straight_arc o p)

theorem route_relative (x y : P.X) (g : M.group) :
    P.relative x y (W.route o x y g) = g := by
  rw [route,P.relative_comp,W.straight_relative,P.relative_cross,one_mul]

variable [ContinuousConstSMul M.group M.space]

theorem route_comp (x y z : P.X) (g h : M.group) :
    W.route o x y g ≫ W.route o y z h = W.route o x z (g*h) := by
  let t := P.atSpace (h • P.over z)
  let v := P.atSpace (g • P.over y)
  let w := P.atSpace (g • P.over t)
  have a : h • P.over z = P.over t := (P.over_space _).symm
  have b : g • P.over y = P.over v := (P.over_space _).symm
  have c : g • P.over t = P.over w := (P.over_space _).symm
  have d : (g*h) • P.over z = P.over w := by rw [mul_smul,a,c]
  rw [W.route_via o x b,W.route_via o y a,W.route_via o x d,Category.assoc,
    ← Category.assoc (P.cross b),← W.straight_cross o b c,Category.assoc,
    P.cross_comp _ _ d rfl,← Category.assoc,W.straight_comp]

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

