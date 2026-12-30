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

public import LeanK6.Rigidity.SphereComparisons.Framed
public import LeanK6.Rigidity.SphereComparisons.SeamDouble
public import LeanK6.Rigidity.Cohomology.Sphere.FiberCohomology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option Elab.async false
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 36000
set_option maxRecDepth 1600

/-! # The doubled action on the framed sphere and its twist-power quotient

The surjection from framed disks gives the action on the same doubled
invariant space. The trace-zero summand below uses the same constituent
as the original action on the sphere. -/

noncomputable section

open TensorProduct

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts
open Constituent Atlas LocalSystems.Edge

section

variable {k U P Q : Type*} [Field k] [AddCommGroup U] [Module k U] [Group P] [Group Q]

private theorem conjugation_through (f : P →* Q) (ρ : P →* Module.End k U)
    (τ : Q →* Module.End k U) (read : ∀ g, τ (f g) = ρ g) (g : P) (x : Module.End k U) :
    Adjoint.conjAction ρ g x = Adjoint.conjAction τ (f g) x := by
  rw [Adjoint.conj_apply, Adjoint.conj_apply, ← map_inv f, read, read]

theorem dual_through (f : P →* Q) (ρ : P →* Module.End k U)
    (τ : Q →* Module.End k U) (read : ∀ g, τ (f g) = ρ g) :
    (Adjoint.dualAction τ).comp f = Adjoint.dualAction ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro ℓ
  apply LinearMap.ext
  intro x
  change ℓ (τ (f g)⁻¹ x) = ℓ (ρ g⁻¹ x)
  rw [← map_inv f, read]

/-- Descend to a monoid of endomorphisms along a surjection of groups.
The kernel inclusion makes the chosen lift immaterial. -/
def sphereEndDescent {M : Type*} [Monoid M] (f : P →* Q) (hf : Function.Surjective f)
    (ρ : P →* M) (ker : f.ker ≤ ρ.ker) : Q →* M where
  toFun x := ρ (Function.surjInv hf x)
  map_one' := MonoidHom.mem_ker.mp
    (ker (MonoidHom.mem_ker.mpr (Function.surjInv_eq hf 1)))
  map_mul' := by
    intro x y
    rw [← map_mul]
    apply ρ.div_mem_ker_iff.mp
    apply ker
    apply f.div_mem_ker_iff.mpr
    rw [map_mul, Function.surjInv_eq hf, Function.surjInv_eq hf,
      Function.surjInv_eq hf]

theorem read_descent {M : Type*} [Monoid M] (f : P →* Q) (hf : Function.Surjective f)
    (ρ : P →* M) (ker : f.ker ≤ ρ.ker) (g : P) :
    sphereEndDescent f hf ρ ker (f g) = ρ g :=
  ρ.div_mem_ker_iff.mp (ker (f.div_mem_ker_iff.mpr (Function.surjInv_eq hf (f g))))

end

section

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A := J)))
  (H : Integral k J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))

local notation "W" => invSpace (Label.act (doubleWord e p))
local notation "G" => FundamentalGroup (SphereSpace p h) (sphereBase p h y)
local notation "f" => framedSpherePush p h y
local notation "S" => invariantsToEndomorphisms e T hs H p

def doubleSphere : G →* Module.End k W :=
  sphereEndDescent f (framedSpherePush_surjective p h y)
    (doubleFramed e T hs p) (seam_double_sphere_kernel e T hs p h y)

theorem doubleSphere_push (g : FramedLifts.Γ p) :
    doubleSphere e T hs p h y (f g) = doubleFramed e T hs p g :=
  read_descent f (framedSpherePush_surjective p h y) (doubleFramed e T hs p)
    (seam_double_sphere_kernel e T hs p h y) g

variable {r : ℕ} (hr : T.curl ^ r = 1)
local notation "N" => relations p r f
local notation "π" => collapse p r f

include hr in
theorem doubleSphere_kernel :
    N ≤ (doubleSphere e T hs p h y).ker :=
  seam_double_relations e T hs hr p h y (doubleSphere e T hs p h y)
    (doubleSphere_push e T hs p h y)

def doubleSphereRoot : (G ⧸ N) →* Module.End k W :=
  QuotientGroup.lift _ _ (doubleSphere_kernel e T hs p h y hr)

theorem doubleSphereRoot_mk (g : G) :
    doubleSphereRoot e T hs p h y hr (π g) =
      doubleSphere e T hs p h y g :=
  QuotientGroup.lift_mk _ _ _

theorem invariantsToEndomorphisms_sphere_lift (g : FramedLifts.Γ p) (w : W) :
    S (doubleFramed e T hs p g w) =
      Adjoint.conjAction (fullLinear e T hs p h y) (f g) (S w) :=
  (invariantsToEndomorphisms_framed e T hs H p g w).trans
    (conjugation_through f (CurlFramed e T hs p) (fullLinear e T hs p h y)
      (full_read e T hs p h y) g (S w))

theorem invariantsToEndomorphisms_sphere (g : G) (w : W) :
    S (doubleSphere e T hs p h y g w) =
      Adjoint.conjAction (fullLinear e T hs p h y) g (S w) := by
  obtain ⟨b, rfl⟩ := framedSpherePush_surjective p h y g
  rw [doubleSphere_push, invariantsToEndomorphisms_sphere_lift]

theorem invariantsToEndomorphisms_sphereRoot_lift (g : G) (w : W) :
    S (doubleSphere e T hs p h y g w) =
      Adjoint.conjAction (quotientLinear e T hs p h y hr) (π g) (S w) :=
  (invariantsToEndomorphisms_sphere e T hs H p h y g w).trans
    (conjugation_through π (fullLinear e T hs p h y) (quotientLinear e T hs p h y hr)
      (fun _ => rfl) g (S w))

theorem invariantsToEndomorphisms_sphereRoot (g : G ⧸ N) (w : W) :
    S (doubleSphereRoot e T hs p h y hr g w) =
      Adjoint.conjAction (quotientLinear e T hs p h y hr) g (S w) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [doubleSphereRoot_mk, invariantsToEndomorphisms_sphereRoot_lift]

include H in
/-- Pass vanishing from the colored disk with twist powers to the framed sphere with the
same prescribed powers. -/
theorem doubleSphereRoot_rigid [NeZero r]
    (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p))) :
    Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) :=
  (RibbonOperators.Orientation.dual_rigid_iff _ _ _ (invariantsToEndomorphisms_sphereRoot e T hs H p h y hr)).mpr
    (sphere_rigid e T hs p h y hr ((invariantsToEndomorphisms_root_rigid_iff e T hs H hr p).mp rigid))

/-- The trace-zero endomorphisms of this constituent split off the dual
doubled sphere block with its specified quotient action. -/
def doubleSphereRoot_piece (ordered : OrderedSemisimple e T p)
    (b : Simple (fullLinear e T hs p h y)) :
    SplitAdj b.act
      ((Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)).comp π) := by
  rw [dual_through π (doubleSphere e T hs p h y)
    (doubleSphereRoot e T hs p h y hr)
    (doubleSphereRoot_mk e T hs p h y hr)]
  exact RibbonOperators.Orientation.coefficient _ _ _ (invariantsToEndomorphisms_sphere e T hs H p h y)
    (Classical.choice (splits (full_split e T hs p h y ordered) b))

end

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
