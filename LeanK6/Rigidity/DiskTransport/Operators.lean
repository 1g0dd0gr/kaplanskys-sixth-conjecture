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

public import LeanK6.Rigidity.DiskTransport.Tracks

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

namespace Slots

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)


local notation "W" => invSpace (Action.src (multiAction C T m) i)
local notation "A" => multiAction C T m
local notation "V" => invSpace (Label.act (wordOf C p))
local notation "L" => Pieces.leaf (pieces C T m) i

def ribbonMoves (u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))) :
    Subgroup G where
  carrier := {x | ∃ (f : L ≃ₗ[ℂ] L) (hf : f ∈ (pieces C T m).moves i i),
    ∀ η, c.fiber.dualMap (u.T x⁻¹ η) = dualMove (A) f hf (c.fiber.dualMap η)}
  one_mem' := by
    refine ⟨_,(pieces C T m).stay i,fun η => ?_⟩
    rw [inv_one,map_one]
    rfl
  mul_mem' := by
    rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨g.trans f,moves_trans C T m i hg hf,fun η => ?_⟩
    rw [mul_inv_rev,map_mul,mul_apply_eq_comp,eg,ef]
    rfl
  inv_mem' := by
    rintro x ⟨f,hf,ef⟩
    have hg := moves_inv C T m i hf
    refine ⟨f.symm,hg,fun η => ?_⟩
    rw [inv_inv]
    have e := ef (u.T x η)
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one] at e
    apply LinearMap.ext
    intro z
    let w := onInv _ _ f.symm.toLinearMap ((A).moves _ hg) z
    have h : onInv _ _ f.toLinearMap ((A).moves _ hf) w = z :=
      Subtype.ext (f.apply_symm_apply z.val)
    change c.fiber.dualMap (u.T x η) z = c.fiber.dualMap η w
    exact (congrArg (c.fiber.dualMap (u.T x η)) h.symm).trans (LinearMap.congr_fun e w).symm

theorem inside_action {a b : ℕ} (hab : a ≤ b)
    (h : Inside (cut C T m i) (m+1) a b) :
    D.at c.braid (geo r p.length a b) ∈ ribbonMoves c u := by
  obtain ⟨f,w,hf,hw,e⟩ := inside_turn C T m i a (b-a) (by rwa [Nat.add_sub_of_le hab])
  have h' : Tracks C T (twist p.length a (b-a)) w := (c.size ▸ hw)
  have ht := (c.track.inv.cat h').cat c.track
  let g : colored p := ⟨_,ht.labels⟩
  have hT : u.T (D.at c.braid (geo r p.length a b)) = u.T (law.push g) :=
    D.read_at c.braid (geoMotion p.length a b) g rfl
  have eq (z : W) : artinOf C T p g (c.fiber z) =
      c.fiber (onInv _ _ f.toLinearMap ((A).moves f hf) z) := by
    apply Subtype.ext
    rw [Tracks.artin (g:=g) ht]
    simp only [LinearEquiv.trans_apply,Arrival.read,LinearEquiv.symm_apply_apply,e,onInv_val]
    rfl
  refine ⟨f,hf,fun η => ?_⟩
  have hInv : u.T (D.at c.braid (geo r p.length a b))⁻¹ = u.T (law.push g⁻¹) := by
    rw [map_inv law.push g]
    let x := D.at c.braid (geo r p.length a b)
    calc
      u.T x⁻¹ = u.T x⁻¹ * (u.T (law.push g) * u.T (law.push g)⁻¹) := by
        rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by
        rw [← mul_assoc,← hT,← map_mul,show x⁻¹ * D.at c.braid (geo r p.length a b) = 1 from
          inv_mul_cancel x,map_one,one_mul]
  rw [hInv,law.read]
  apply LinearMap.ext
  intro z
  change η (artinOf C T p (g⁻¹)⁻¹ (c.fiber z)) =
    η (c.fiber (onInv _ _ f.toLinearMap ((A).moves f hf) z))
  rw [inv_inv,eq]

end Slots

end LeanK6.Divisibility.RootForms
end
