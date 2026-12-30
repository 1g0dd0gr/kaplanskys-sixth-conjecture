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

public import LeanK6.Rigidity.DiskTransport.Labels
public import LeanK6.Rigidity.BoundaryForms.Factor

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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)


local notation "U" => centralFamily hm hi r
local notation "L" => orderedSystem D hm hi c
variable {d d' : Complements C T m i r} (γ : d ⟶ d')

namespace Slots

theorem on_fiber (x : Labelled m r) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    ∃ (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf i)
      (hf : f ∈ (pieces C T m).moves i i),
      ∀ v : (L).fiber ((U).total.obj (rootPoint x.proj,d)),
      read hm (restriction D c hi).T x ((specialize D hm hi c ((U).slice d')).app _
        ((L).parallel ((U).total.map (𝟙 (rootPoint x.proj) ×ₘ γ)) v)) =
        dualMove (multiAction C T m) f hf
          (read hm (restriction D c hi).T x ((specialize D hm hi c ((U).slice d)).app _ v)) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨f,hf,e⟩ := disk_braid D hm hi c γ x
  refine ⟨f,hf,fun v => ?_⟩
  let F := (U).slice d
  let F' := (U).slice d'
  let δ := (U).total.map (𝟙 (rootPoint x.proj) ×ₘ γ)
  let w := (L).parallel (F.compare x) v
  let b := eqToHom (F.agrees x).symm ≫ δ ≫ eqToHom (F'.agrees x)
  have t : (L).parallel b w = (L).parallel (F'.compare x) ((L).parallel δ v) := by
    dsimp only [b,w]
    erw [← (L).parallel_comp,← (L).parallel_comp,F.compare_eq,F'.compare_eq,
      eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
    rfl
  rw [specialize_read,specialize_read,← t]
  change (restriction D c hi).fiber (read _ (orderedRep D c) (F'.lift x)
    ((system (arity hm hi) (orderedRep D c)).parallel b w)) = _
  rw [read_parallel,orderedRep,MonoidHom.comp_apply,map_inv]
  exact e _

end Slots

namespace Block

variable {D hm hi} (A : Block D hm hi)

theorem transport_dual (x : (rootAtlas m r).Orb) (v : A.coefficients.fiber x) :
    (L).parallel ((U).total.map (𝟙 x ×ₘ γ)) ((A.dual c ((U).slice d)).app x v) =
      (A.dual c ((U).slice d')).app x v := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  obtain ⟨z,hz⟩ : ∃ z : Labelled m r, rootPoint z.proj = x :=
    ⟨Gluing.representative x,Gluing.projects x⟩
  subst x
  apply (specialize_bijective D hm hi c ((U).slice d') _).injective
  apply (read hm (restriction D c hi).T z).injective
  obtain ⟨f,hf,e⟩ := Slots.on_fiber D hm hi c γ z
  rw [e,A.dual_app,A.dual_app]
  unfold inclusion blockInsert
  rw [read_flat]
  apply LinearMap.ext
  intro y
  exact congrArg (read hm A.ρ z v) (Subtype.ext ((pieces C T m).pass hf y.val))

end Block

end LeanK6.Divisibility.RootForms
end
