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

public import LeanK6.Moduli.RootStacks.Rotations.TurnFrame
public import LeanK6.Moduli.RootStacks.Equations.SewComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement
open CategoryTheory Orbifold RootSpace Moduli.RootCurve
open scoped CategoryTheory.Prod
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {C D : Tree 3}

def object (x : RootCurve 3 r) := (turn (seed x)).curve

theorem object_eq (x : Frame C r ℂ) : object x.curve = (turn x).curve :=
  congrArg (fun v => (turn v).curve) (Frame.fromCurve_curve x)

theorem fixed {x : RootCurve 3 r} (h : x.tree = C) :
    object x = (turn (Frame.fromCurve x h)).curve := by subst C;rfl

def arrow {x y : RootCurve 3 r} (a : x ⟶ y) : object x ⟶ object y :=
  (send (transport a)).complex

theorem arrow_scale {x y : RootCurve 3 r} (a : x ⟶ y) (k : Index 3) :
    (arrow a).scale k = a.scale (pick k) := transport_scale a _

theorem arrow_eq {x : Frame C r ℂ} {y : Frame D r ℂ} (a : Frame.Transport x y) :
    arrow a.complex ≫ eqToHom (object_eq y) = eqToHom (object_eq x) ≫ (send a).complex := by
  apply RootCurve.Arrow.ext
  intro k
  change (arrow a.complex).scale k * (eqToHom (object_eq y)).scale k =
    (eqToHom (object_eq x)).scale k * ((send a).scale k : ℂ)
  rw [eq_scale,eq_scale,arrow_scale,mul_one,one_mul]
  rfl

def functor (r : ℕ) : RootCurve 3 r ⥤ RootCurve 3 r where
  obj x := object x
  map p := arrow p
  map_id x := by
    apply RootCurve.Arrow.ext
    intro k
    rw [arrow_scale];rfl
  map_comp p q := by
    apply RootCurve.Arrow.ext
    intro k
    change _ = (arrow p).scale k * (arrow q).scale k
    rw [arrow_scale,arrow_scale,arrow_scale]
    rfl

open Affine

variable [NeZero r]
def natural (C : Tree 3) (r : ℕ) [NeZero r] :
    NaturalMap (framed C r) (framed (flipTree C) r) where
  app x := (framedPoints _ _ _).symm (turn (framedPoints _ _ _ x))
  push_app f x := by
    apply (framedPoints _ _ _).injective
    rw [framed_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply,turn_push,framed_natural]

def regular (C : Tree 3) (r : ℕ) [NeZero r] :
    Algebraic.Regular (framed C r) (framed (flipTree C) r) :=
  (natural C r).regular

theorem regular_app [Algebra ℂ R] (x : (framed C r).Pt R) :
    framedPoints _ _ _ ((regular C r).app x) = turn (framedPoints C r R x) := by
  rw [regular,NaturalMap.regular_app]
  exact Equiv.apply_symm_apply _ _

theorem turn_continuous {Y : Type*} [TopologicalSpace Y] {x : Y → Frame C r ℂ}
    (hx : Continuous fun z => (x z).curve) : Continuous fun z => (turn (x z)).curve := by
  let X := (framedPoints C r ℂ).symm ∘ x
  have a : Continuous X :=
    (framedComplex C r).symm.continuous.comp (hx.subtype_mk (fun _ => rfl)) |>.congr fun z =>
      congrArg (framedPoints C r ℂ).symm (Frame.fromCurve_curve (x z))
  have h := (regular_continuous (regular C r)).comp a
  refine ((framedComplex _ _).continuous.comp h).subtypeVal.congr fun z => ?_
  change (framedPoints _ _ ℂ ((regular C r).app (X z))).curve = _
  rw [regular_app]
  simp only [X,Function.comp_apply,Equiv.apply_symm_apply]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
