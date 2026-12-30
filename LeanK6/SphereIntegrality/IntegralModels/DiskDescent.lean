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

public import LeanK6.SphereIntegrality.IntegralModels.Disk
public import LeanK6.SphereIntegrality.IntegralModels.LiftTorsion
public import LeanK6.SphereIntegrality.IntegralModels.Apply

@[expose] public section
noncomputable section
namespace SphereIntegrality
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Latitude
open LocalSystems.Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6800
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter

variable {α G : Type} [Group G] (p : List α) (r : ℕ) [NeZero r]
    {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CharZero K]

def TiltTarget (Γ : Type) [Group Γ] : Prop :=
  ∀ {n : ℕ} [NeZero n] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] [CharZero K] (A : Γ →* Matrix (Fin n) (Fin n) K),
    Submodule.span K (Set.range A) = ⊤ → (∀ g, ‖(A g).det‖ = 1) → HasTilts A ∅

omit [NeZero r] [IsUltrametricDist K] [CharZero K] in
theorem disk_lift (q : FramedLifts.Γ p →* G) (onto : Function.Surjective q)
    {S : Set G} (sub : aroundSet p q ⊆ S) (A : G →* Matrix (Fin n) (Fin n) K)
    (c : LocalConditions A S r) :
    ∃ B : DiskGroup p r →* Matrix (Fin n) (Fin n) K,
      (∀ u, B (toDisk p r u) = A (q u)) ∧ Submodule.span K (Set.range B) = ⊤ ∧
      (∀ u, ‖(B u).det‖ = 1) := by
  have ker : SphericalChart.relations p r (MonoidHom.id _) ≤ (A.comp q).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change A (q (x^r)) = 1
    rw [map_pow]
    exact c.2.2 _ (sub ⟨x,hx,rfl⟩)
  let B := QuotientGroup.lift _ _ ker
  have eq (u) : B (toDisk p r u) = A (q u) := rfl
  refine ⟨B,eq,top_unique ?_,?_⟩
  · rw [← c.1]
    apply Submodule.span_mono
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,rfl⟩ := onto g
    exact ⟨_,eq u⟩
  · intro u
    obtain ⟨x,rfl⟩ := toDisk_onto p r u
    rw [eq]
    exact c.2.1 _

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

omit [NeZero r] in
theorem descend_rep {M : Type} [Monoid M] (Y : DiskGroup p r →* M)
    (triv : ∀ x, framedSpherePush p h y x = 1 → toDisk p r (x^r) = 1 →
      Y (toDisk p r x) = 1) :
    ∃ T : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* M,
      ∀ x, T (framedSpherePush p h y x) = Y (toDisk p r x) := by
  have ker := kill_gauge p r h y Y.toHomUnits
    (fun x e f => Units.ext (triv x e f))
  let U := (framedSpherePush p h y).liftOfSurjective (framedSpherePush_surjective p h y)
    ⟨_,ker⟩
  refine ⟨(Units.coeHom M).comp U,fun x => ?_⟩
  have eq : U (framedSpherePush p h y x) = Y.toHomUnits (toDisk p r x) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  exact congrArg Units.val eq

theorem descend_tilts
    {S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))}
    (inside : S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)))
    (A : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →*
      Matrix (Fin n) (Fin n) K)
    (pow : ∀ g ∈ S, A (g^r) = 1)
    (B : DiskGroup p r →* Matrix (Fin n) (Fin n) K)
    (eq : ∀ x, B (toDisk p r x) = A (framedSpherePush p h y x))
    (tilts : HasTilts B ∅) : HasTilts A S := by
  obtain ⟨F,θ,hθ,hg⟩ := tilts
  have triv (x) (hx : framedSpherePush p h y x = 1) (hr : toDisk p r (x^r) = 1) :
      F.representation (toDisk p r x) = 1 := by
    apply (Series.detector K).torsion atTop (NeZero.pos r)
    · rw [← map_pow,← map_pow,hr,map_one]
    · rw [F.rep_specialise,eq,hx,map_one]
  obtain ⟨T,eT⟩ := descend_rep p r h y F.representation triv
  have test (g) (mem : g ∈ aroundSet p (framedSpherePush p h y)) : T (g^r) = 1 := by
    obtain ⟨x,hx,rfl⟩ := mem
    rw [← map_pow,eT,test_pow p r hx,map_one]
  let u := Function.surjInv (framedSpherePush_surjective p h y)
  have section_eq (g) : framedSpherePush p h y (u g) = g := Function.surjInv_eq _ _
  let s := fun g => toDisk p r (u g)
  have sp (g) : F.representation (s g) = T g := by rw [← eT,section_eq]
  have sa (g) : B (s g) = A g := by rw [eq,section_eq]
  let L := F.transport (t' := S) s T sp sa (fun g hS =>
    ⟨r,NeZero.pos r,pow g hS,conjugate_powers T test g (inside hS)⟩)
  exact ⟨L,θ,hθ,fun g => hg (s g)⟩

theorem sphere_of_disk
    (input : ∀ {α : Type} (p : List α), 3 ≤ p.length → ∀ (r : ℕ) [NeZero r],
      TiltTarget (DiskGroup p r)) : SphereTilts := by
  intro α p h y r _ S sub inside n _ K _ _ _ _ A c
  obtain ⟨B,eq,full,det⟩ :=
    disk_lift p r _ (framedSpherePush_surjective p h y) sub A c
  exact descend_tilts p r h y inside A c.2.2 B eq (input p h r K B full det)

end SphereIntegrality
end
