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

public import LeanK6.SphereIntegrality.Arithmetic.FramePeriod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Periodic meridians and trivial adjoint framing on each sphere constituent -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts Constituent
open Atlas LocalSystems.Edge LocalSystems.Edge.Based SNC Geo.Latitude
open LeanK6.PeriodMaps.Crossing
open scoped Classical
set_option maxHeartbeats 435000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 190000

section
variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    {τ : G →* Module.End ℂ W} (b : Simple τ)

theorem constituent_scalar (g : G) (c : ℂ)
    (act : τ g = c • (1 : Module.End ℂ W)) :
    b.act g = c • (1 : Module.End ℂ ↥b.W) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun act v.val

theorem constituent_one (g : G) (act : τ g = 1) :
    b.act g = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun act v.val

theorem adjoint_scalar {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (τ : G →* Module.End ℂ W)
    (g) (c : ℂ) (triv : τ g = c • (1 : Module.End ℂ W)) :
    Adjoint.adj τ g = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun (Outer.conj_scalar τ g c triv) v.val

end

section
variable {α V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (A : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    (θ : α → ℂˣ) (ρ : DiskBraids.colored p →* Module.End ℂ V)
    (read : ∀ g, A (framedSpherePush p h y g) = framedAction p θ ρ g)
    (b : Simple A)

include read in
theorem adjoint_winding (i : Fin p.length) :
    Adjoint.adj b.act (framedSpherePush p h y (FramedLifts.mark p i)) = 1 := by
  exact adjoint_scalar b.act _ _ (constituent_scalar b _ _ (on_wind p _ _ _ _ read (Torus.axis i)))

end

section
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : J ≃ₐ[ℂ] LeanK6.GroundField.SplitAlg ℂ d) (T : LeanK6.ColoredSpheres.Braid.Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (b : Piece e T hs p h y)

theorem adjoint_frame (i : Fin p.length) :
    Adjoint.adj b.act (framedSpherePush p h y (FramedLifts.mark p i)) = 1 :=
  adjoint_winding p h y (fullLinear e T hs p h y) (curlUnit e T hs)
    (RibbonOperators.artinAction e T p) (full_read e T hs p h y) b i

variable {r : ℕ} (pw : T.curl ^ r = 1)
include pw

theorem constituent_power (t) (ht : t ∈ aroundSet p (framedSpherePush p h y)) :
    b.act (t ^ r) = 1 := by
  apply constituent_one
  let π := collapse p r (framedSpherePush p h y)
  let V := quotientLinear e T hs p h y pw
  have down : V.comp π = fullLinear e T hs p h y :=
    raiseRep_down p _ _ _ _ (full_read e T hs p h y) r (curlUnit_power e T hs pw)
      (RibbonOperators.artinAction_pow e T hs pw p)
  have rel : π (t ^ r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (OrderedPowers.relation _ _ ht)
  rw [← down, MonoidHom.comp_apply, rel, map_one]

end
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
