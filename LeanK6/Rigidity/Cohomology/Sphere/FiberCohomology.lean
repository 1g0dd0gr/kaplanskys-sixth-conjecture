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

public import LeanK6.Rigidity.Cohomology.Sphere.Fiber
public import LeanK6.Rigidity.Cohomology.Sphere.Transversals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))



abbrev fullLinear := (SNC.linearEnd k _).comp (sphereRibbonAction e T hs p h y)

theorem full_read (g:FramedLifts.Γ p) :
    fullLinear e T hs p h y (framedSpherePush p h y g) =
      framedAction p (curlUnit e T hs) (RibbonOperators.artinAction e T p) g :=
  sphereRibbonAction_read e T hs p h y g

theorem full_split (ordered:OrderedSemisimple e T p) :
    (ordinary (fullLinear e T hs p h y)).SplitAction:=by
  letI:=DiskBraids.pure_finite p
  exact split_on_X p _ _ _ _ (full_read e T hs p h y) (framedSpherePush_surjective p h y)
    (Period.split_of_finite_index _ (H p) ordered)

variable {r:ℕ} (hr:T.curl^r=1)

abbrev quotientLinear :=
  raiseRep p _ _ _ _ (full_read e T hs p h y) r (curlUnit_power e T hs hr)
    (artinAction_pow e T hs hr p)

theorem sphere_rigid [NeZero r] (rigid : Rigid (doubled p r (rootedAction e T hs hr p))) :
    Rigid (doubledX (quotientLinear e T hs p h y hr)) := by
  exact factor_rigid p _ _ _ _ (full_read e T hs p h y) r (curlUnit_power e T hs hr)
    (artinAction_pow e T hs hr p) (framedSpherePush_surjective p h y)
    (rootedAction e T hs hr p) (rootedAction_mk e T hs hr p) rigid

abbrev SplitAdj {K G E W:Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Nontrivial W]
    (σ:G→*Module.End K W) (τ:G→*Module.End K E) := Summand (Adjoint.adj σ) τ

def sphere_piece (ordered:OrderedSemisimple e T p) (b:Simple (fullLinear e T hs p h y)) :
    SplitAdj b.act
      ((doubledX (quotientLinear e T hs p h y hr)).comp (collapse p r (framedSpherePush p h y))) :=
  factor_summand p _ _ _ _ (full_read e T hs p h y) r (curlUnit_power e T hs hr)
    (artinAction_pow e T hs hr p) b.act
    (Classical.choice (splits (full_split e T hs p h y ordered) b))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

open SNC
variable {J:Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))



abbrev Piece := Simple (fullLinear e T hs p h y)

variable (b : Piece e T hs p h y)
abbrev pieceAuto := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ b.W).toMonoidHom.comp
  b.act.toHomUnits

abbrev PieceCharts :=
  Atlas.Charts (SphereSpace p h) (↥b.W ≃ₗ[ℂ] ↥b.W) (sphereNeighborhoods p h).Index

theorem piece_system :
    ∃ B:PieceCharts e T hs p h y b, Changes.algebra B (sphereBase p h y) = b.act:=by
  obtain ⟨B,hB⟩:=sphere_prescribed_holonomy p h (pieceAuto e T hs p h y b)
  refine ⟨B,MonoidHom.ext fun g=>?_⟩
  change (B.holonomy (sphereBase p h y) g).toLinearMap = _
  rw [hB]
  rfl

def MiddleAndZero {X Y W M L:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    {j:C(X,Y)} {d:ℕ} (A:Boundary j d) (B:Atlas.Charts X (W≃ₗ[ℂ]W) M)
    (U:Cover Y L) : Prop :=
    A.IsMiddle (B.changeGroup (endZero ℂ W)) ∧
    Subsingleton (H1 (B.changeGroup (endZero ℂ W)) j U)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
