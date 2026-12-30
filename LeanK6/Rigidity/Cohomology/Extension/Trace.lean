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

public import LeanK6.Rigidity.Cohomology.Extension.Sections
public import LeanK6.Rigidity.PeriodMaps.Adjoint
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The adjoint local system on the constituent with the trace-zero coefficient. -/

noncomputable section

namespace LeanK6.PeriodMaps.Atlas.Charts
open Set Filter Topology
open scoped unitInterval
set_option maxHeartbeats 950000

variable {Y G H ι : Type*} [TopologicalSpace Y] [Group G] [Group H]
  (D : Atlas.Charts Y G ι) (φ : G →* H)

def changeGroup : Atlas.Charts Y H ι where
  U := D.U
  op := D.op
  cov := D.cov
  g i y := φ (D.g i y)
  trans i j x hi hj := (D.trans i j x hi hj).mono (fun y e => by
    simpa only [map_mul,map_inv] using congrArg φ e)

theorem changeGroup_transit {p : unitInterval → Y} {a b : unitInterval} {g : G}
    (t : D.Transit p a b g) : (D.changeGroup φ).Transit p a b (φ g) := by
  induction t with
  | piece i h u =>
    simpa only [val,changeGroup,map_mul,map_inv] using
      (Transit.piece (D:=D.changeGroup φ) (p:=p) i h u)
  | join _ _ il ir =>
    rw [map_mul]
    exact il.join ir

theorem changeGroup_T {x y : Y} (p : Path x y) :
    (D.changeGroup φ).T p = φ (D.T p) :=
  Transit.unique p.continuous ((D.changeGroup φ).reads p) (D.changeGroup_transit φ (D.reads p))

theorem changeGroup_holonomy (x : Y) (g : FundamentalGroup Y x) :
    (D.changeGroup φ).holonomy x g = φ (D.holonomy x g) := by
  obtain ⟨p,rfl⟩ := PathClasses.onto g
  change ((D.changeGroup φ).T p)⁻¹ = φ ((D.T p)⁻¹)
  rw [D.changeGroup_T,map_inv]

end LeanK6.PeriodMaps.Atlas.Charts

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

section EndZero
variable (K W : Type*) [Field K] [AddCommGroup W] [Module K W]

def linearEnd : (W ≃ₗ[K] W) →* Module.End K W where
  toFun := LinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := by ext; rfl

variable [CharZero K] [FiniteDimensional K W] [Nontrivial W]

abbrev TraceFree := ↥(Adjoint.traceZero K W)

def endZero : (W ≃ₗ[K] W) →* (TraceFree K W ≃ₗ[K] TraceFree K W) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (TraceFree K W)).toMonoidHom.comp
    (Adjoint.adj (linearEnd K W)).toHomUnits

theorem endZero_action (g : W ≃ₗ[K] W) :
    ((endZero K W g).toLinearMap : Module.End K (TraceFree K W)) =
      (Adjoint.adj (linearEnd K W)) g := rfl

end EndZero

open LocalSystems.Edge
variable {X V I : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
  (o : X) [FiniteDimensional ℂ V] [Nontrivial V] (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

theorem trace_adjoint :
    Changes.algebra (B.changeGroup (endZero ℂ V)) o =
      Adjoint.adj (Changes.algebra B o):=by
  apply MonoidHom.ext
  intro g
  change ((B.changeGroup (endZero ℂ V)).holonomy o g).toLinearMap=_
  rw [Atlas.Charts.changeGroup_holonomy,endZero_action]
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change Adjoint.conjAction (linearEnd ℂ V) (B.holonomy o g) a.val=
      Adjoint.conjAction (Changes.algebra B o) g a.val
  rw [Adjoint.conj_apply,Adjoint.conj_apply]
  change _=(B.holonomy o g).toLinearMap * a.val * (B.holonomy o g⁻¹).toLinearMap
  rw [map_inv (B.holonomy o)]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SNC
