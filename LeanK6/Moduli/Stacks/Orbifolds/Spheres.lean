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

public import LeanK6.Moduli.Stacks.Orbifolds.ClosedHermitianForm
public import LeanK6.Moduli.Stacks.Orbifolds.Uniformization
public import LeanK6.Rigidity.SphereActions.Stacks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r]

theorem labelled_simply_connected (hm : 2 ≤ m) : SimplyConnectedSpace (Labelled m r) :=
  Universal.kahler_simply_connected (kahler hm) (P := Labelled.param r) (paving m r)

local instance baseTopology : TopologicalSpace ((spheres r).cover m).space :=
  inferInstanceAs (TopologicalSpace (Labelled m r))

local instance moving : ContinuousConstSMul ((spheres r).cover m).group ((spheres r).cover m).space :=
  inferInstanceAs (ContinuousConstSMul (Twisted m r) (Labelled m r))

abbrev sphereAtlas (m r : ℕ) [NeZero r] : Atlas := Action.atlas ((spheres r).cover m)

def spherePoint (p : Labelled m r) : (sphereAtlas m r).Orb :=
  (sphereAtlas m r).vertex (⟨p⟩ : Action.Chart ((spheres r).cover m))

def sphere_presentation (hm : 2 ≤ m) : (sphereAtlas m r).Orb ≌ Point ((spheres r).cover m) := by
  have : SimplyConnectedSpace ((spheres r).cover m).space := labelled_simply_connected hm
  exact Action.presentationEquivalence ((spheres r).cover m)

def sphere_paths (hm : 2 ≤ m) (p q : Labelled m r) :
    (spherePoint p ⟶ spherePoint q) ≃ Twisted m r := by
  have : SimplyConnectedSpace ((spheres r).cover m).space := labelled_simply_connected hm
  exact {
    toFun := fun w => Point.label ((Action.labels ((spheres r).cover m)).map w)
    invFun := fun g => Action.route ((spheres r).cover m) ⟨p⟩ ⟨q⟩ g
    left_inv := fun w => Action.reconstruct ((spheres r).cover m) w
    right_inv := fun g => Action.label_route ((spheres r).cover m) ⟨p⟩ ⟨q⟩ g }

def sphere_loops (hm : 2 ≤ m) (p : Labelled m r) :
    (spherePoint p ⟶ spherePoint p) ≃* Twisted m r where
  __ := sphere_paths hm p p
  map_mul' u v := Action.label_comp ((spheres r).cover m) u v

theorem sphere_jump (hm : 2 ≤ m) {p q : Labelled m r} (g : Twisted m r) (h : g • q = p) :
    sphere_paths hm p q ((sphereAtlas m r).jump
      (show (⟨p⟩ : Action.Chart ((spheres r).cover m)) ⟶ ⟨q⟩ from ⟨g,h⟩)) = g :=
  Action.label_jump ((spheres r).cover m)
    (show (⟨p⟩ : Action.Chart ((spheres r).cover m)) ⟶ ⟨q⟩ from ⟨g,h⟩)

theorem sphere_inertia (hm : 2 ≤ m) (p : Labelled m r) (g : Twisted m r) (h : g • p = p) :
    sphere_loops hm p ((sphereAtlas m r).inertia (⟨p⟩ : Action.Chart ((spheres r).cover m))
      (show (⟨p⟩ : Action.Chart ((spheres r).cover m)) ⟶ ⟨p⟩ from ⟨g,h⟩)) = g :=
  sphere_jump hm g h

end LeanK6.Divisibility.Orbifold
end
