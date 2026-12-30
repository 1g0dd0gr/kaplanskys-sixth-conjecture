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

public import LeanK6.Rigidity.SphereActions.Cover
public import LeanK6.ColoredSpheres.Cabling.Conjugate

@[expose] public section

set_option autoImplicit false

/-! §4.1. The braids act on the labelled stable spheres. The r-th powers of
the twists act trivially, so the group of motions modulo these powers acts,
and the frames of the marks act trivially. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

variable {m r : ℕ} [NeZero r]

theorem still_stable {g : Disk m} (hg : g ∈ still m r) (y : Stable m r) : g • y = y := by
  have h : (fun y : Stable m r => g • y) = id :=
    dense_open.equalizer (continuous_const_smul g) continuous_id (funext fun u => by
      change g • u.toStable = u.toStable
      rw [← Roots.smul_stable,mem_still.mp hg])
  exact congrFun h y

namespace Labelled

theorem mem_smul (g : Disk m) {y : Stable m r} {q : Patch m r} (h : y ∈ q.V) :
    g • y ∈ (q.smul g).V := by
  change g⁻¹ • g • y ∈ q.V
  rwa [inv_smul_smul]

/-- The sphere and its labels are moved by a braid. -/
def shift (g : Disk m) (p : Labelled m r) : Labelled m r := point (g • p.proj) (p.patch.smul g)

theorem shift_patch (g : Disk m) (p : Labelled m r) : ∀ᶠ u in stalk (g • p.proj),
    (shift g p).patch.f u = QuotientGroup.mk' (relators m r) g * p.patch.f (g⁻¹ • u) :=
  patch_point (mem_smul g p.mem_patch)

instance action : MulAction (Disk m) (Labelled m r) where
  smul := shift
  one_smul p := by
    refine ext (one_smul _ p.proj) (Eventually.frequently ?_)
    filter_upwards [shift_patch 1 p] with u hu
    refine hu.trans ?_
    rw [map_one,one_mul,inv_one,one_smul]
  mul_smul g h p := by
    refine ext (mul_smul g h p.proj) (Eventually.frequently ?_)
    have e : g • h • p.proj = (g*h) • p.proj := (mul_smul _ _ _).symm
    have k := stalk_smul g (shift_patch h p)
    have k' := shift_patch g (shift h p)
    change ∀ᶠ u in stalk (g • h • p.proj), _ at k'
    rw [e] at k k'
    filter_upwards [shift_patch (g*h) p,k,k'] with u a b c
    refine a.trans (Eq.trans ?_ c.symm)
    rw [b,map_mul,mul_assoc,mul_inv_rev,mul_smul]

theorem smul_proj (g : Disk m) (p : Labelled m r) : (g • p).proj = g • p.proj := rfl

theorem smul_patch (g : Disk m) (p : Labelled m r) : ∀ᶠ u in stalk (g • p.proj),
    (g • p).patch.f u = QuotientGroup.mk' (relators m r) g * p.patch.f (g⁻¹ • u) :=
  shift_patch g p

theorem continuous_proj : Continuous (Bundle.TotalSpace.proj : Labelled m r → Stable m r) :=
  FiberBundle.continuous_proj _ _

instance : ContinuousConstSMul (Disk m) (Labelled m r) where
  continuous_const_smul g := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    refine continuousAt_of ((continuous_const_smul g).continuousAt.comp
      continuous_proj.continuousAt) (p.patch.smul g) (mem_smul g p.mem_patch) ?_
    filter_upwards [p.patch_near] with p' h
    filter_upwards [smul_patch g p',stalk_smul g h] with u a b
    refine a.trans ?_
    rw [b]
    rfl

theorem relators_smul {g : Disk m} (hg : g ∈ relators m r) (p : Labelled m r) : g • p = p := by
  have st := relators_still hg
  refine ext (still_stable st p.proj) (Eventually.frequently ?_)
  filter_upwards [smul_patch g p] with u hu
  refine hu.trans ?_
  have one : QuotientGroup.mk' (relators m r) g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  rw [one,one_mul,mem_still.mp (inv_mem st)]

variable (m r) in
/-- The action of the braids modulo the relators. -/
def barHom : Bar m r →* Equiv.Perm (Labelled m r) :=
  QuotientGroup.lift _ (MulAction.toPermHom (Disk m) (Labelled m r)) fun g hg =>
    MonoidHom.mem_ker.mpr (Equiv.ext (relators_smul hg))

variable (m r) in
/-- The braid of a motion, modulo the relators. -/
def classes : Twisted m r →* Bar m r :=
  Twisted.lift ((QuotientGroup.mk' (relators m r)).comp
    ((ordered m).subtype.comp (MonoidHom.fst _ _))) (by
      rintro x (⟨b,⟨g,l,t,h,e⟩,rfl⟩ | ⟨i,rfl⟩)
      · change QuotientGroup.mk' (relators m r) b.val ^ r = 1
        rw [e,← map_pow,conj_pow]
        exact (QuotientGroup.eq_one_iff _).mpr
          ((inferInstance : (relators m r).Normal).conj_mem _ (twist_relator h) g)
      · change QuotientGroup.mk' (relators m r) 1 ^ r = 1
        rw [map_one,one_pow])

instance twistedAction : MulAction (Twisted m r) (Labelled m r) :=
  MulAction.compHom _ ((barHom m r).comp (classes m r))

theorem motion_smul (x : Motion m) (p : Labelled m r) :
    QuotientGroup.mk' (OrderedPowers.colored (turning m) r) x • p = x.1.val • p := rfl

/-- A braid carries the action of a motion to the one of its conjugate. -/
theorem move_smul (c : Disk m) (g : Twisted m r) (p : Labelled m r) :
    c • (g • p) = conjDisk r c g • (c • p) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [conjDisk_mk,motion_smul,motion_smul,smul_smul,smul_smul]
  change _ = (c * x.1.val * c⁻¹ * c) • p
  rw [inv_mul_cancel_right]

theorem geo_smul (a b : ℕ) (p : Labelled m r) : geo r m a b • p = twist m a (b-a) • p := rfl

end Labelled
end LeanK6.PeriodMaps.Spheres
end
