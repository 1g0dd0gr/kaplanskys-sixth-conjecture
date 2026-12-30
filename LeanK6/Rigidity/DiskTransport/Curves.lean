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

public import LeanK6.Rigidity.DiskTransport.Dual
public import LeanK6.Rigidity.BoundaryForms.Dual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod


open Slots GeneralForms
open RootSpace Presentations
open scoped CategoryTheory.Prod
section

variable {m n r : ℕ} [NeZero r] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
  {β : ℕ → ℕ} {f : Twisted m r →* Twisted n r}
  (U : Gluing (Parameters β m r) (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)
  {d d' : RootSpace.Factors β m r} (γ : d ⟶ d')

theorem parameter_square (x : (RootSpace.atlas m r).Orb) :
    (baseSquare (atFactor U d)).arrows.app x ≫
          U.total.map (𝟙 (fromCurves.obj x) ×ₘ ((RootSpace.product β m r).functor.map γ)) =
      fromCurves.map ((RootSpace.family U).map (𝟙 x ×ₘ γ)) ≫
          (baseSquare (atFactor U d')).arrows.app x := by
  change _ = fromCurves.map (toCurves.map (U.total.map
    (fromCurves.map (𝟙 x) ×ₘ ((RootSpace.product β m r).functor.map γ)))) ≫ _
  rw [fromCurves.map_id]
  exact ((rootComparison (m:=n) (r:=r)).arrows.naturality
    (U.total.map (𝟙 (fromCurves.obj x) ×ₘ ((RootSpace.product β m r).functor.map γ)))).symm

theorem transport_atFactor (L : LocalSystem (rootAtlas n r).Orb)
    (x : (RootSpace.atlas m r).Orb)
    (v : L.fiber ((atFactor U d).base.obj (fromCurves.obj x)))
    (v' : L.fiber ((atFactor U d').base.obj (fromCurves.obj x)))
    (h : L.parallel (U.total.map (𝟙 (fromCurves.obj x) ×ₘ ((RootSpace.product β m r).functor.map γ))) v = v') :
    (L.pull fromCurves).parallel ((RootSpace.family U).map (𝟙 x ×ₘ γ))
      (L.T ((baseSquare (atFactor U d)).arrows.app x) v) =
      L.T ((baseSquare (atFactor U d')).arrows.app x) v' := by
  rw [pull_parallel]
  exact (square_vector L (parameter_square U γ x) v).trans
    (congrArg (L.T ((baseSquare (atFactor U d')).arrows.app x)) h)

end

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)


variable [Fact (2 ≤ m)] [Fact (2 ≤ p.length-1)] [IsSemisimpleRing J]
local notation "U" => centralFamily hm hi r
variable (c : Arrival C T p m i) {d d' : RootSpace.Factors (cut C T m i) m r} (γ : d ⟶ d')
local notation "L" => orderedSystem D hm hi c

namespace Block

variable {D hm hi} (A : Block D hm hi)

theorem transport_pDual (x : (RootSpace.atlas m r).Orb) (v : A.quotient.fiber x) :
    ((L).pull fromCurves).parallel ((RootSpace.family (U)).map (𝟙 x ×ₘ γ))
      ((A.pDual c d).app x v) = (A.pDual c d').app x v := by
  obtain ⟨w,rfl⟩ := (A.atQuotient x).surjective v
  rw [A.pDual_eq,A.pDual_eq]
  let y := fromCurves.obj x
  exact transport_atFactor (U) γ (L) x
    ((A.dual c (atFactor (U) d)).app y w) ((A.dual c (atFactor (U) d')).app y w)
    (A.transport_dual c ((RootSpace.product (cut C T m i) m r).functor.map γ) y w)

end Block

end LeanK6.Divisibility.RootForms
end
