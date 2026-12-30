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
public import LeanK6.Main

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic Crossing
open scoped Classical

theorem projective_of_local_kernel
    {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    {r : ℕ} [NeZero r] (irr : Constituent.Extension.Irreducible τ)
    (pw : ∀ t ∈ aroundSet p (framedSpherePush p h y), τ (t^r) = 1)
    (zero : let U := aroundSet p (framedSpherePush p h y)
            Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : U => 1) (meridian U)) = ⊥) :
    LocalSystems.Common.ProjectiveForm τ := by
  obtain ⟨S,_,sub,inside,gen⟩ :=
    framed_generators p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  let := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  have power (t : S) : τ (t.val^r) = 1 :=
    conjugate_powers τ pw t.val (inside t.property)
  apply projective_of_sphere_tilts Tilt.sphere_tilts p h y sub inside gen (r := r)
  refine ⟨irr,power,LocalSystems.rigid_of_parabolic τ S _ gen ?_ ?_⟩
  · intro t
    apply finite_image r
    intro i
    rw [MonoidHom.comp_apply,meridian_axis,← map_pow,power]
  apply (Submodule.eq_bot_iff _).mpr
  intro c hc
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ((Submodule.eq_bot_iff _).mp zero) _ (test_restrictions sub (Cochain.rep _ b) hc)

end SphereIntegrality
end
