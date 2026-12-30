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

public import LeanK6.Moduli.RootStacks.Rotations.TurnAnalytic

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

variable [NeZero r]

theorem object_continuous : Continuous (object (r:=r)) := by
  refine on_fixed (x:=id) (y:=id (α:=RootCurve 3 r)) continuous_id continuous_id ?_
  intro C D
  let Y := {z : RootCurve 3 r // z.tree = C ∧ z.tree = D}
  let x (z : Y) := Frame.fromCurve z.val z.property.1
  have a : Continuous (fun z : Y => (x z).curve) :=
    (continuous_subtypeVal : Continuous (fun z : Y => z.val)).congr fun z =>
      (Frame.curve_fromCurve _ z.property.1).symm
  exact (turn_continuous a).congr fun z => (fixed z.property.1).symm

theorem arrow_continuous :
    Continuous (fun z : Arrows 3 r => (⟨_,_,arrow z.hom⟩ : Arrows 3 r)) := by
  refine arrows_continuous (object_continuous.comp (atlas 3 r).source)
    (object_continuous.comp (atlas 3 r).target) _ ?_
  intro k
  exact (cont_scale (pick k)).congr fun z => (arrow_scale _ k).symm

def analytic (r : ℕ) [NeZero r] : Atlas.Map (atlas 3 r) (atlas 3 r) where
  base := functor r
  objects := object_continuous
  arrows := arrow_continuous

section
variable {A B : Orbifold.Atlas} (F : Atlas.Map A B)

def spreadFamily : Atlas.Family A A B where
  base := CategoryTheory.Prod.fst _ _ ⋙ F.base
  objects := F.objects.comp continuous_fst
  arrows := F.arrows.comp continuous_fst

theorem fixed_vertical (x : A.Obj) {a b : A.Orb} (p : a ⟶ b) :
    ((spreadFamily F).right x).induced.map p = 𝟙 (B.vertex (F.base.obj x)) := by
  refine A.induction (fun {a b} u =>
    ((spreadFamily F).right x).induced.map u = 𝟙 (B.vertex (F.base.obj x))) ?_ ?_ ?_ p
  · intro y z q
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [Atlas.Map.map_segment]
    exact B.segment_refl _
  · intro y z g
    rw [Atlas.Map.map_jump]
    change B.jump (F.base.map (𝟙 x)) = _
    rw [F.base.map_id,B.jump_id]
  · intro y z w p q h k
    rw [CategoryTheory.Functor.map_comp,h,k]
    exact Category.id_comp (𝟙 _)

def spreadIso :
    (spreadFamily F).induced ≅ CategoryTheory.Prod.fst A.Orb A.Orb ⋙ F.induced :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
    change F.induced.map f.1 ≫ ((spreadFamily F).right (A.point y.1)).induced.map f.2 = _
    rw [fixed_vertical]
    exact Category.comp_id (F.induced.map f.1))

end

abbrev family (r : ℕ) [NeZero r] := spreadFamily (analytic r)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
