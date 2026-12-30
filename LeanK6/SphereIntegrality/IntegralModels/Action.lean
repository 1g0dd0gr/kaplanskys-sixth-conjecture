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
public import LeanK6.Rigidity.SphereActions.Stacks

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

open Harmonic Spheres
variable {α : Type} (p : List α) (r : ℕ) [NeZero r]

namespace DiskGroup

theorem uncolour_braid (b : colored p) : uncoloured p (braid p b) = b.val := by
  rw [uncoloured,MonoidHom.comp_apply,forget_braid]; rfl

theorem uncolour_wind (z : Torus.Wind (Fin p.length)) : uncoloured p (wind p z) = 1 := by
  rw [uncoloured,MonoidHom.comp_apply,forget_wind,map_one]

def classes : DiskGroup p r →* Bar p.length r :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relators p.length r)).comp (uncoloured p)) (by
    have eq : aroundSet p (MonoidHom.id _) = tested p := Set.image_id _
    rw [SphericalChart.relations,eq,same_relations]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,MonoidHom.comp_apply]
    apply (QuotientGroup.eq_one_iff _).mpr
    rcases hg with ⟨b,⟨u,l,t,ht,hb⟩,rfl⟩ | ⟨i,rfl⟩
    · change uncoloured p ((braid p b)^r) ∈ relators p.length r
      rw [map_pow,uncolour_braid,hb,show u⁻¹ * twist p.length l t * u =
        u⁻¹ * twist p.length l t * (u⁻¹)⁻¹ by rw [inv_inv],conj_pow]
      exact (inferInstance : (relators p.length r).Normal).conj_mem _
        (Subgroup.subset_normalClosure ⟨l,t,ht,rfl⟩) _
    · change uncoloured p (wind p (Torus.axis i) ^ r) ∈ relators p.length r
      rw [map_pow,uncolour_wind,one_pow]
      exact one_mem _)

omit [NeZero r] in
theorem classes_toDisk (u) :
    classes p r (toDisk p r u) = QuotientGroup.mk' (relators p.length r) (uncoloured p u) :=
  rfl

abbrev fromPure : Twisted p.length r →* DiskGroup p r :=
  diskRoot p r (MonoidHom.id _)

theorem on_pure (x : Twisted p.length r) :
    classes p r (fromPure p r x) = Labelled.classes p.length r x := by
  obtain ⟨⟨b,z⟩,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [fromPure,diskRoot_mk,classes_toDisk,classes_mk,motionLift_mk,map_mul,uncolour_braid,
    uncolour_wind,mul_one]
  rfl

theorem kernel : {x | classes p r x = 1}.Finite := by
  refine (frames_finite.image (fromPure p r)).subset ?_
  rintro x (hx : classes p r x = 1)
  obtain ⟨u,rfl⟩ := toDisk_onto p r x
  obtain ⟨b,z,rfl⟩ := braid_wind p u
  rw [classes_toDisk,map_mul,uncolour_braid,uncolour_wind,mul_one] at hx
  obtain ⟨hb,he⟩ := relators_motion ((QuotientGroup.eq_one_iff _).mp hx)
  have trivial : toDisk p r (braid p b) = 1 := by
    have e := congrArg (fromPure p r) he
    rw [fromPure,diskRoot_mk,motionLift_mk,map_one,mul_one,map_one] at e
    exact e
  refine ⟨_,⟨z,rfl⟩,?_⟩
  rw [fromPure,diskRoot_mk,motionLift_mk,map_one,map_one,one_mul,map_mul,trivial,one_mul]

theorem finite_fibres (b : Bar p.length r) : (classes p r ⁻¹' {b}).Finite := by
  rcases Set.eq_empty_or_nonempty (classes p r ⁻¹' {b}) with e|⟨x,hx⟩
  · rw [e]; exact Set.finite_empty
  refine ((kernel p r).image fun a => x*a).subset fun y hy => ?_
  refine ⟨x⁻¹*y,?_,mul_inv_cancel_left _ _⟩
  change classes p r (x⁻¹*y) = 1
  rw [map_mul,map_inv,show classes p r x = b from hx,show classes p r y = b from hy,inv_mul_cancel]

instance action : MulAction (DiskGroup p r) (Labelled p.length r) :=
  MulAction.compHom _ ((Labelled.barHom p.length r).comp (classes p r))

theorem act (g : DiskGroup p r) (x : Labelled p.length r) :
    g • x = Labelled.barHom p.length r (classes p r g) x := rfl

instance continuous : ContinuousConstSMul (DiskGroup p r) (Labelled p.length r) :=
  ⟨fun g => barHom_continuous (classes p r g)⟩

theorem proper {K : Set (Labelled p.length r)} (hK : IsCompact K) :
    {g : DiskGroup p r | ∃ x ∈ K, g • x ∈ K}.Finite :=
  (bar_proper hK).preimage' fun b _ => finite_fibres p r b

theorem cocompact : ∃ K : Set (Labelled p.length r), IsCompact K ∧
    ∀ x, ∃ g : DiskGroup p r, g • x ∈ K := by
  obtain ⟨K,hK,h⟩ := twisted_cocompact p.length r
  refine ⟨K,hK,fun x => ?_⟩
  obtain ⟨g,hg⟩ := h x
  refine ⟨fromPure p r g,?_⟩
  rw [act,on_pure]
  exact hg

theorem moves (h : 2 ≤ p.length) :
    (immersed (r := r) h).Moves (DiskGroup p r) := by
  intro g
  obtain ⟨u,rfl⟩ := toDisk_onto p r g
  obtain ⟨σ,v,hv,mv⟩ := slope_braid r (uncoloured p u)
  exact ⟨σ,v,hv,fun i x => mv i x.proj⟩

def domain (h : 2 ≤ p.length) : Elliptic.ClosedHermitianForm (DiskGroup p r) (Labelled p.length r) :=
  (immersed h).kahler (moves p r h) (fun _ hK => proper p r hK) (cocompact p r)

end DiskGroup
end SphereIntegrality
end
