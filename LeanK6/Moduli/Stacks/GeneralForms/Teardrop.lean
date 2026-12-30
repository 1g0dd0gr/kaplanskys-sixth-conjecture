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

public import LeanK6.Moduli.Stacks.GeneralForms.Overlap
public import LeanK6.Moduli.Stacks.GeneralForms.WeakTransport
public import LeanK6.Moduli.Stacks.GeneralForms.Slices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms



namespace Teardrop
open Orbifold.WeightedLine
open scoped unitInterval

def scale (y : Obj) (z : ℂˣ) : Obj :=
  ⟨z.val * y.u,z.val ^ 2 * y.v,y.ok.imp (mul_ne_zero z.ne_zero)
    (mul_ne_zero (pow_ne_zero 2 z.ne_zero))⟩

def arrow (y : Obj) (z : ℂˣ) : Orbifold.Arrow Obj :=
  ⟨scale y z,y,⟨z,z.ne_zero,rfl,rfl⟩⟩

theorem continuous_arrow (y : Obj) : Continuous (arrow y) := by
  have e : Continuous (scale y) := continuous_induced_rng.mpr
    ((Units.continuous_val.mul continuous_const).prodMk
      ((Units.continuous_val.pow 2).mul continuous_const))
  exact continuous_induced_rng.mpr (e.prodMk (continuous_const.prodMk Units.continuous_val))

def orbit {x y : Obj} (g : x ⟶ y) : Path (⟨x,y,g⟩ : Orbifold.Arrow Obj) ⟨y,y,𝟙 y⟩ where
  toFun t := arrow y (PathConnectedSpace.somePath (Units.mk0 g.val g.property.1) 1 t)
  continuous_toFun := (continuous_arrow y).comp (PathConnectedSpace.somePath _ _).continuous
  source' := by
    rw [Path.source]
    exact arrow_ext (Obj.ext g.property.2.1 g.property.2.2) rfl rfl
  target' := by
    rw [Path.target]
    exact arrow_ext (Obj.ext (by simp [arrow,scale]) (by simp [arrow,scale])) rfl rfl

theorem orbit_edge {x y : Obj} (g : x ⟶ y) :
    atlas.segment ⟦(orbit g).map atlas.source⟧ = atlas.jump g := by
  have e := atlas.square (orbit g)
  change atlas.segment ⟦(orbit g).map atlas.source⟧ ≫ atlas.jump (𝟙 y) =
    atlas.jump g ≫ atlas.segment (.refl y) at e
  rwa [atlas.jump_id,atlas.segment_refl,Category.comp_id,Category.comp_id] at e

theorem thin (x y : atlas.Orb) : Subsingleton (x ⟶ y) := by
  refine orb_thin _ coherent ?_ x y
  intro p q g
  rw [← orbit_edge g]
  exact coherent_path _ coherent _

theorem class_zero (E : LocalSystem atlas.Orb) (z : E.H) : z = 0 := by
  obtain ⟨b,rfl⟩ := E.class_surjective z
  exact thin_class thin E b (atlas.vertex hub) (fun y => ⟨Groupoid.inv (route (atlas.point y))⟩)

theorem period_zero (r : Representatives atlas.Orb) (E : LocalSystem atlas.Orb)
    (ss : E.Semisimple) (z : E.H) : r.lift E ss z = 0 := by
  rw [class_zero E z,map_zero]

theorem weak_zero {J : Type*} [Fintype J] (C : J → Neighborhood atlas)
    (cover : ∀ x, ∃ i, x ∈ (C i).O) (E : LocalSystem atlas.Orb)
    (D : ∀ i, Density (C i) E) (b : E.Z) (h : WeakHarmonic C D b) : b = 0 :=
  weak_vanishes C cover D _ h (class_zero _ _)

def canonical : Representatives atlas.Orb where
  lift _ _ := 0
  represents E _ c := (map_zero E.classOf).trans (class_zero E c).symm
  natural P _ _ _ := (map_zero P.pushZ).symm

theorem normalized_regular (E : LocalSystem atlas.Orb) (ss : E.Semisimple) (z : E.H)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ξ : C(V,Obj)) (x : V) :
    Normalized E (canonical.lift E ss z) ∧
    (chart (A:=atlas) ξ).RegularAt E (canonical.lift E ss z) x ∧
    ∀ v, (chart (A:=atlas) ξ).form E (canonical.lift E ss z) x v = 0 :=
  ⟨fun _ => rfl,regular_zero x,derivative_const 0 x⟩

end Teardrop


end LeanK6.Divisibility.GeneralForms
end
