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

public import LeanK6.SphereIntegrality.Arithmetic.FinitePatches
public import LeanK6.SphereIntegrality.Arithmetic.FrameReduction
public import LeanK6.Rigidity.Cohomology.Sphere.StableAtlas
public import LeanK6.Rigidity.Cohomology.Sphere.Ordered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Affine periods on the compactification of the spherical quotient

Apply stable reduction to the linear extension by one coordinate. This
turns the power relations on the finite framed tests into finite order
of the affine action of all transverse coordinate meridians.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts Constituent
open Atlas LocalSystems.Edge LocalSystems.Edge.Based SNC Geo.Latitude
open LeanK6.PeriodMaps.Crossing
open scoped Classical
set_option maxHeartbeats 620000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 190000

section
variable {α K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] (p : List α) (f : FramedLifts.Γ p →* G)
    (P : Period K G V)
    (hz : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : ↥(aroundSet p f) => 1) (Sphere.meridian (aroundSet p f))))
    (mark_trivial : ∀ i, P.T (f (FramedLifts.mark p i)) = 1)

include hz mark_trivial in
theorem liftBraid_auto (g : FramedLifts.Γ p) :
    Based.action P (f g) = framedAuto p (fun _ => (1 : Kˣ)) (liftBraid p f P) g := by
  apply LinearEquiv.toLinearMap_injective
  rw [framedAuto_end]
  change Based.upper P (f g) = _
  exact liftBraid_framed p f P hz mark_trivial g
end

section
variable {α K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (θ : α → Kˣ) (ρ : DiskBraids.colored p →* Module.End K V)
    (R : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* (V ≃ₗ[K] V))
    (idn : ∀ g, R (framedSpherePush p h y g) = framedAuto p θ ρ g)
    (r : ℕ) (hr : 0 < r) (phase : ∀ i, θ i ^ r = 1)
    (kill : ∀ b ∈ DiskBraids.turns p, (ρ b)^r = 1)

include idn hr phase kill in
theorem torsion_of_arc {M : Type} [Fintype M] [DecidableEq M]
    {F : Type*} [TopologicalSpace F] (z : F)
    (f : C(Poly M true × F,SphereSpace p h))
    (s : Path (sphereBase p h y) (f (SNC.middle M,z))) (i : M)
    (mer : ArcInput p h (f.comp (pin z i))) :
    TorsionLift R (externalMeridian M z f s i) := by
  change TorsionLift _ (PointCollisions.around s ((tangentMeridian M z i).map f.continuous))
  rw [move_base s ((tangentMeridian M z i).map f.continuous)
    ((circle SNC.half).map (f.comp (pin z i)).continuous)
    (congrArg f (pin_half z i)) (fun t => congrArg f (pin_circle z i t))]
  refine LimitOver.finite p h y θ ρ R idn _ ?_ _
  exact LimitOver.of_arc p h θ ρ r hr phase kill _ mer
end

section
variable {α K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (P : Period K (FundamentalGroup (SphereSpace p h) (sphereBase p h y)) V)
    (hz : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : ↥(aroundSet p (framedSpherePush p h y)) => 1)
        (Sphere.meridian (aroundSet p (framedSpherePush p h y)))))
    {r : ℕ} (hr : 0 < r)
    (power : ∀ t ∈ aroundSet p (framedSpherePush p h y), P.T (t^r) = 1)
    (mark_trivial : ∀ i, P.T (framedSpherePush p h y (FramedLifts.mark p i)) = 1)

include hz hr power mark_trivial

theorem lifted_meridian {M : Type} [Fintype M] [DecidableEq M]
    {F : Type*} [TopologicalSpace F] (z : F)
    (f : C(Poly M true × F,SphereSpace p h))
    (s : Path (sphereBase p h y) (f (SNC.middle M,z))) (i : M)
    (mer : ArcInput p h (f.comp (pin z i))) :
    TorsionLift (Based.action P) (externalMeridian M z f s i) := by
  let φ := framedSpherePush p h y
  exact torsion_of_arc p h y (fun _ => (1 : Kˣ)) (liftBraid p φ P) (Based.action P)
    (liftBraid_auto p φ P hz mark_trivial) r hr (fun _ => one_pow _)
    (liftBraid_power p φ P hz power) z f s i mer

theorem transverse_lift [PathConnectedSpace (SphereSpace p h)]
    {Y : Type*} [TopologicalSpace Y] {m : ℕ} {j : C(SphereSpace p h,Y)}
    (A : Boundary j m) (I : Transverse p h A) : FiniteMeridians P A := by
  intro b
  letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
  intro i
  exact (lifted_meridian p h y P hz hr power mark_trivial 0 (A.patch b).part
    (Based.stem (sphereBase p h y) _) i (I b i)).order
end

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
