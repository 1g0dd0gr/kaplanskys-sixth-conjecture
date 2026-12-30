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

public import LeanK6.Rigidity.Cohomology.Sphere.Gauge
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidActions
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeAssembly
public import LeanK6.Rigidity.Cohomology.Sphere.Atlas
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeDecompose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal RealCuts
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5800
variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))

def affineRibbonAction := framedAuto p (curlUnit e T hs) (RibbonOperators.artinAction e T p)

theorem affineRibbonAction_end (g : FramedLifts.Γ p) :
    (affineRibbonAction e T hs p g).toLinearMap = CurlFramed e T hs p g := rfl

theorem affineRibbonAction_one (g : FramedLifts.Γ p) (a : CurlFramed e T hs p g = 1) :
    affineRibbonAction e T hs p g = 1 := by
  apply LinearEquiv.toLinearMap_injective
  exact a

theorem access_pole (m : ℕ) :
    Nonempty (Path (atStartGauge m).1 (StartPole m)) := by
  have pc : IsPathConnected {c : ℂ | ∀ i, c ≠ (StartF m).1.val i} := by
    have h := Special.complex_complement_pathConnected (Set.finite_range (StartF m).1.val).countable
    have e' : {c : ℂ | ∀ i, c ≠ (StartF m).1.val i} = (Set.range (StartF m).1.val)ᶜ := by
      ext c
      simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_range,not_exists,ne_eq,eq_comm]
    exact e'.symm ▸ h
  haveI : PathConnectedSpace (PolePlane (StartF m)) :=
    isPathConnected_iff_pathConnectedSpace.mp pc
  exact PathConnectedSpace.joined _ _

local notation "N" => (p.length-3)

theorem sphere_kernel (stem : Path (atStartGauge N).1 (StartPole N))
    (radius : Fin (N+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀i j,j≠i → radius i < |startMark N j-startMark N i|)
    (pole : ∀i,CurlFramed e T hs p (gaugeToFramed p h (poleFactor (atStartGauge N) stem
      (poleGen N radius pos near i))) = 1)
    (rigid : CurlFramed e T hs p (gaugeToFramed p h (loop (rigidGaugeLoop _ (atStartGauge N)))) = 1) :
    (framedSpherePush p h y).ker ≤ (affineRibbonAction e T hs p).ker := by
  let K := (affineRibbonAction e T hs p).ker
  let q := QuotientGroup.mk' K
  have hq (g : FramedLifts.Γ p) : q g = 1 ↔ g ∈ K :=
    QuotientGroup.eq_one_iff g
  have l := framedSpherePush_ker_le_of_generators p h y q stem radius pos near
    (fun i => (hq _).mpr (affineRibbonAction_one e T hs p _ (pole i)))
    ((hq _).mpr (affineRibbonAction_one e T hs p _ rigid))
  exact fun g hg => (hq g).mp (l hg)

abbrev RepAt := FundamentalGroup (SphereSpace p h) (sphereBase p h y) →*
    (invSpace (word e p).act ≃ₗ[k] invSpace (word e p).act)

def via (ker : (framedSpherePush p h y).ker ≤ (affineRibbonAction e T hs p).ker) : RepAt e p h y :=
  (framedSpherePush p h y).liftOfSurjective (framedSpherePush_surjective p h y)
    ⟨affineRibbonAction e T hs p,ker⟩

theorem via_push (ker : (framedSpherePush p h y).ker ≤ (affineRibbonAction e T hs p).ker)
    (g : FramedLifts.Γ p) :
    via e T hs p h y ker (framedSpherePush p h y g) = affineRibbonAction e T hs p g := by
  unfold via
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal RealCuts
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5800
variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))


theorem descends :
    (framedSpherePush p h y).ker ≤ (affineRibbonAction e T hs p).ker := by
  obtain ⟨stem⟩ := access_pole (p.length-3)
  obtain ⟨r,pos,far⟩ := chosenRadii (p.length-3)
  refine sphere_kernel e T hs p h y stem r pos
    (fun i j ne => (show r i < 2*r i by linarith [pos i]).trans (far i j ne)) ?_ ?_
  · intro i
    obtain ⟨b,z,g,j,H,hi,hb,hz⟩:=gaugeToFramed_pole_decomp p h stem r pos far i
    rw [H]
    exact RibbonOperators.gauge_pole e T hs p b z g j hi hb hz
  · obtain ⟨b,z,H,hb,hz⟩:=gaugeToFramed_rigid_decomp p h
    rw [H]
    exact RibbonOperators.gauge_rigid e T hs p b z hb hz

/-- The group action on the framed spherical quotient. -/
def sphereRibbonAction : RepAt e p h y :=
  via e T hs p h y (descends e T hs p h y)

theorem sphereRibbonAction_push (g : FramedLifts.Γ p) :
    sphereRibbonAction e T hs p h y (framedSpherePush p h y g) = affineRibbonAction e T hs p g :=
  via_push _ _ _ _ _ _ _ _

theorem sphereRibbonAction_read (g : FramedLifts.Γ p) :
    (sphereRibbonAction e T hs p h y (framedSpherePush p h y g)).toLinearMap = CurlFramed e T hs p g := by
  rw [sphereRibbonAction_push,affineRibbonAction_end]

theorem sphereRibbonAction_units (r:ℕ) (hr:0<r) (a:T.curl^r=1)
    (u:∀ b z, (RibbonOperators.artinAction e T p b).HasEigenvalue z →
      z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹)
    (g : FundamentalGroup (SphereSpace p h) (sphereBase p h y)) (z:k)
    (hz : Module.End.HasEigenvalue (sphereRibbonAction e T hs p h y g).toLinearMap z) :
    z≠0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  obtain ⟨b,rfl⟩:=framedSpherePush_surjective p h y g
  rw [sphereRibbonAction_read] at hz
  exact curlFramed_units e T hs p hr a u b z hz

theorem sphereRibbonAction_atlas :
    ∃ D : Atlas.Charts (SphereSpace p h)
      (invSpace (word e p).act ≃ₗ[k] invSpace (word e p).act)
      (sphereNeighborhoods p h).Index,
      D.holonomy (sphereBase p h y) = sphereRibbonAction e T hs p h y ∧
      ∀ g : FramedLifts.Γ p,
        (D.holonomy (sphereBase p h y) (framedSpherePush p h y g)).toLinearMap =
          CurlFramed e T hs p g := by
  obtain ⟨D,d⟩ := sphere_prescribed_holonomy p h (sphereRibbonAction e T hs p h y)
  exact ⟨D,d,fun g => by rw [d,sphereRibbonAction_read]⟩


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
