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

public import LeanK6.Rigidity.SphereComparisons.High
public import LeanK6.Rigidity.PeriodMaps.OrderedSystems

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 6900
set_option maxRecDepth 6200

/-! Ordered systems for one block and its orientation double.
Use the semisimplicity statement for the dual doubled block to obtain
the corresponding statement for the original block. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace Constituent
open ColoredDisk ColoredDisk.FramedLifts

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (H : Integral k J) (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
  {r : ℕ} (hr : T.curl ^ r = 1)

local notation "W" => invSpace (Label.act (doubleWord e p))
local notation "S" => invariantsToEndomorphisms e T hs H p
local notation "E" => LinearEquiv.trans (LinearEquiv.symm (RibbonOperators.Orientation.traceDual S)) S
local notation "D" => Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)
local notation "L" => toRoot p r (framedSpherePush p h y)

theorem ordered_dual_read (g : FramedLifts.Γ p) (x : Module.Dual k W) :
    E (D (L g) x) =
      Adjoint.conjAction (artinAction e T p) (FramedLifts.forget p g) (E x) := by
  have read (b : FramedLifts.Γ p) :
      doubleSphereRoot e T hs p h y hr (L b) =
        artinOf (diagonal e) (T.doubled hs) p (FramedLifts.forget p b) := by
    rw [toRoot, MonoidHom.comp_apply, doubleSphereRoot_mk,
      doubleSphere_push]
    rfl
  have core : D (L g) x =
      Adjoint.dualAction (artinOf (diagonal e) (T.doubled hs) p) (FramedLifts.forget p g) x := by
    change (doubleSphereRoot e T hs p h y hr (L g)⁻¹).dualMap x =
      (artinOf (diagonal e) (T.doubled hs) p (FramedLifts.forget p g)⁻¹).dualMap x
    rw [← map_inv L, read, map_inv]
  rw [core]
  obtain ⟨w, rfl⟩ := (RibbonOperators.Orientation.traceDual S).surjective x
  rw [← invariantsToEndomorphisms_traceDual, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, invariantsToEndomorphisms_conjugation]

include H in
theorem ordered_of_dual {G : Type*} [Group G]
    (u : G ≃* orderedRoot p h y r)
    (sem : (((ordinary D).pull (orderedRoot p h y r).subtype).pull
      u.toMonoidHom).SplitAction) :
    OrderedSemisimple e T p := by
  let A := (((ordinary D).pull (orderedRoot p h y r).subtype).pull u.toMonoidHom).T
  let B := (artinAction e T p).comp (ColoredDisk.H p).subtype
  apply ordered_of_endomorphisms B
  refine splitAction_transport A (Adjoint.conjAction B) E sem ?_ ?_
  · intro g
    obtain ⟨b, hb, he⟩ := (u g).property
    refine ⟨⟨FramedLifts.forget p b, hb⟩, ?_⟩
    intro x
    change E (D (u g).val x) =
      Adjoint.conjAction (artinAction e T p) (FramedLifts.forget p b) (E x)
    change L b = (u g).val at he
    rw [← he]
    exact ordered_dual_read e T hs H p h y hr b x
  intro b
  have hb : FramedLifts.forget p (FramedLifts.braid p b.val) ∈ ColoredDisk.H p := by
    rw [forget_braid]
    exact b.property
  let w : orderedRoot p h y r :=
    ⟨L (FramedLifts.braid p b.val), ⟨FramedLifts.braid p b.val, hb, rfl⟩⟩
  refine ⟨u.symm w, fun x => ?_⟩
  change E (D (u (u.symm w)).val x) =
    Adjoint.conjAction (artinAction e T p) b.val (E x)
  rw [u.apply_symm_apply]
  change E (D (L (FramedLifts.braid p b.val)) x) = _
  rw [ordered_dual_read, forget_braid]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
