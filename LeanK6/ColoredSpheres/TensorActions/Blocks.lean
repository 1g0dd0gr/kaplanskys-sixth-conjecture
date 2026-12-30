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

public import LeanK6.ColoredSpheres.TensorActions.Powers
public import LeanK6.ColoredSpheres.TensorActions.Words
public import LeanK6.ColoredSpheres.TensorActions.Dual
public import LeanK6.ColoredSpheres.Cabling.OrderedMarkings
public import LeanK6.Rigidity.SphereActions.Weights
public import LeanK6.Rigidity.SphereActions.Stacks

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

/-! §4.1. The block systems of the double are semisimple. The ordered
motions act on the words of the diagonal labels through the tensor powers
of the double, and the invariants are a part of the word. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical
open ColoredDisk ColoredDisk.FramedLifts Latitude
open Harmonic HopfAlgebra
open scoped TensorProduct

variable {J : Type} [Ring J] [HopfAlgebra ℂ J] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (antipode ℂ (A := J))) {r : ℕ}

variable [Module.Finite ℂ J]

/-- §4.1. The ordered motions of the marks act on the word of the double. -/
def wordMotions (hr : T.curl^r = 1) (p : List (Fin n)) :
    Twisted p.length r →* Module.End ℂ (doubleWord e p).X :=
  (Tensor.act (diagonal e) p rfl : _ →* _).comp
    (Tensor.rho (T.doubled hs) (Crossing.prod_involutive hs) (seam_double_curl_power T hs hr) p.length)

/-- §4.1. The motions act semisimply on the words of the double. -/
theorem wordMotions_semisimple [NeZero r] (hr : T.curl^r = 1) (p : List (Fin n))
    (h : 2 ≤ p.length) : Semisimple (wordMotions e T hs hr p) :=
  Powers.semisimple (Spheres.weights r)
    (Tensor.powers (T.doubled hs) (Crossing.prod_involutive hs) (seam_double_curl_power T hs hr))
    (Spheres.chambers r) h (Tensor.act (diagonal e) p rfl) _ fun _ => rfl

variable [NeZero r]

/-- The motions of the ordered sphere act on the invariants of the word. -/
theorem disk_word (hr : T.curl^r = 1) (p : List (Fin n)) (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length)) (g : Twisted p.length r)
    (x : invSpace (doubleWord e p).act) :
    (doubleSphereRoot e T hs p h y hr (diskSphere p h y r g) x).val =
      wordMotions e T hs hr p g x.val := by
  obtain ⟨⟨b,z⟩,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [diskRoot_mk,toRoot,MonoidHom.comp_apply,doubleSphereRoot_mk,
    doubleSphere_push,motionLift_mk]
  change (artinOf (diagonal e) (T.doubled hs) p (FramedLifts.forget p (braid p (orderedIn p b)*wind p z))
    x).val = _
  rw [map_mul,forget_braid,forget_wind,mul_one,artin_val]
  exact Tensor.liftLoop_motion (diagonal e) (T.doubled hs) (Crossing.prod_involutive hs)
    (seam_double_curl_power T hs hr) (diagonal_curl e T hs) p b z _ rfl x.val

/-- §4.1. For the double of the algebra on the sphere, the dual block
systems are semisimple after restricting the action to the ordered
root groups. -/
theorem semisimple_blocks : SemisimpleBlocks e T hs := by
  intro r _ hr p h y
  let ρ := doubleSphereRoot e T hs p h y hr
  let D := diskSphere p h y r
  have hD : Semisimple (ρ.comp D) :=
    (wordMotions_semisimple e T hs hr p (by omega)).part (invSpace (doubleWord e p).act).subtype
      Subtype.val_injective fun g x => disk_word e T hs hr p h y g x
  have hD' : Semisimple ((Adjoint.dualAction ρ).comp D) := by
    have := hD.dual
    have q : Adjoint.dualAction (ρ.comp D) = (Adjoint.dualAction ρ).comp D := by
      apply MonoidHom.ext
      intro g
      change (ρ (D g⁻¹)).dualMap = (ρ (D g)⁻¹).dualMap
      rw [map_inv]
    rwa [q] at this
  have ordered : D.range = orderedRoot p h y r := disk_ordered p h y r
  refine Family.semisimple_range (Adjoint.dualAction ρ) D (orderedRoot p h y r).subtype
    ?_ ?_ hD'
  · intro x
    exact ⟨⟨D x,ordered ▸ ⟨x,rfl⟩⟩,rfl⟩
  · rintro ⟨x,hx⟩
    rw [← ordered] at hx
    exact hx

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
