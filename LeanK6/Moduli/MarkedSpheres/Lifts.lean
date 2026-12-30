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

public import LeanK6.Moduli.MarkedSpheres.Ordered

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r]

theorem labelled_surj (x : Stable m r) : ∃ p : Labelled m r, p.proj = x := by
  obtain ⟨q,_,_,_⟩ := exists_patch x (N:=Set.univ) Filter.univ_mem
  exact ⟨Labelled.point x q,rfl⟩

theorem deck_moves {p q : Labelled m r} (e : p.proj = q.proj) :
    ∃ t : Twisted m r, turns m r t = 1 ∧ t • p = q := by
  obtain ⟨b,h⟩ := q.patch.ratio p.patch (e.symm ▸ q.mem_patch) p.mem_patch
  obtain ⟨d,hd,eq⟩ := b.property
  have shift := quiet_patch b.property p
  obtain ⟨u,-⟩ := h.exists
  have order := still_ordered hd u
  let c : Motion m := (⟨d,order⟩,1)
  refine ⟨QuotientGroup.mk' _ c,still_phases hd order u,?_⟩
  rw [Labelled.motion_smul]
  change d • p = q
  rw [← barHom_mk,eq]
  have hp := quiet_proj b.property p
  refine Labelled.ext (hp.trans e) ?_
  rw [hp]
  exact (shift.and h).mono (fun _ pair => pair.1.trans pair.2.symm) |>.frequently

theorem deck_free {t : Twisted m r} (h : turns m r t = 1) {p : Labelled m r} (fix : t • p = p) :
    t = 1 := by
  obtain ⟨⟨b,z⟩,rfl⟩ := QuotientGroup.mk'_surjective _ t
  rw [turns_mk] at h
  have mem : QuotientGroup.mk' (relators m r) b.val ∈ quiet m r :=
    ⟨b.val,phases_still h,rfl⟩
  have hz := quiet_patch mem p
  rw [Labelled.motion_smul] at fix
  rw [barHom_mk,show b.val • p = p from fix] at hz
  obtain ⟨u,hu⟩ := hz.exists
  have hb := (QuotientGroup.eq_one_iff _).mp (mul_eq_right.mp hu.symm)
  obtain ⟨_,one⟩ := relators_motion hb
  obtain ⟨w,hw⟩ := kernel_wind h
  change z = w ^ r at hw
  rw [split,show (QuotientGroup.mk' _ ((b,1) : Motion m) : Twisted m r) = 1 from one,
    one_mul,hw,show ((1,w ^ r) : Motion m) = ((1,w) : Motion m) ^ r from
      Prod.ext (one_pow r).symm rfl,map_pow,wind_power]

theorem lift_unique {t u : Twisted m r} {p : Labelled m r} (eq : turns m r t = turns m r u)
    (sm : t • p = u • p) : t = u := by
  apply inv_mul_eq_one.mp
  exact deck_free (p:=p) (by rw [map_mul,map_inv,eq,inv_mul_cancel])
    (by rw [mul_smul,← sm,inv_smul_smul])

theorem lift_arrow (p q : Labelled m r) (g : Gauge m r) (h : rotate g p.proj = q.proj) :
    ∃! t : Twisted m r, turns m r t = g ∧ t • p = q := by
  obtain ⟨t,rfl⟩ := turns_onto g
  obtain ⟨s,hs,sm⟩ := deck_moves ((rotate_turns t p).symm.trans h)
  have eq : turns m r (s*t) = turns m r t := by rw [map_mul,hs,one_mul]
  have f : (s*t) • p = q := by rwa [mul_smul]
  exact ⟨s*t,⟨eq,f⟩,fun u hu => lift_unique (hu.1.trans eq.symm) (hu.2.trans f.symm)⟩

theorem labelled_orbit_iff (p q : Labelled m r) :
    (∃ t : Twisted m r, t • p = q) ↔ forget p.proj = forget q.proj := by
  constructor
  · rintro ⟨t,rfl⟩
    exact (labelled_invariant t p).symm
  intro h
  obtain ⟨g,hg⟩ := orbit_iff.mpr h
  obtain ⟨t,ht,_⟩ := lift_arrow p q g hg
  exact ⟨t,ht.2⟩

end LeanK6.Divisibility.Moduli
end
