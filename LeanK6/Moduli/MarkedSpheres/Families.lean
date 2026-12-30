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

public import LeanK6.Moduli.MarkedSpheres.Groupoid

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

variable [NeZero r] {Y : Type*} [TopologicalSpace Y]

theorem lift_section {x : Y → Stable m r} (hx : Continuous x) (y : Y)
    (p : Labelled m r) (hp : p.proj = x y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → Labelled m r, ContinuousOn s U ∧
      s y = p ∧ ∀ z ∈ U, (s z).proj = x z := by
  obtain ⟨e,h,eproj⟩ := Labelled.isCoveringMap.isLocalHomeomorph p
  have he : e p = x y := by rw [← eproj]; exact hp
  refine ⟨x ⁻¹' e.target,e.open_target.preimage hx,show x y ∈ e.target from he ▸ e.map_source h,e.symm ∘ x,
    e.continuousOn_symm.comp hx.continuousOn (fun _ a => a),?_,?_⟩
  · rw [Function.comp_apply,← he,e.left_inv h]
  intro z hz
  exact (congrFun eproj _).trans (e.right_inv hz)

theorem lift_family {p q : Y → Labelled m r} (hp : Continuous p) (hq : Continuous q)
    {g : Y → Gauge m r} (hg : IsLocallyConstant g)
    (link : ∀ y, rotate (g y) (p y).proj = (q y).proj) :
    ∃! t : Y → Twisted m r, IsLocallyConstant t ∧ ∀ y, turns m r (t y) = g y ∧ t y • p y = q y := by
  choose t ht using fun y => (lift_arrow (p y) (q y) (g y) (link y)).exists
  refine ⟨t,⟨?_,ht⟩,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨e,h,proj⟩ := Labelled.isCoveringMap.isLocalHomeomorph (q y)
    have c : Continuous (fun z => t y • p z) := (continuous_const_smul _).comp hp
    have n : t y • p y ∈ e.source := (ht y).2.symm ▸ h
    filter_upwards [hg.eventually_eq y,hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h),
      c.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds n)] with z eq hz h'
    refine lift_unique (p:=p z) ((ht z).1.trans (eq.trans (ht y).1.symm)) ?_
    rw [(ht z).2]
    refine e.injOn hz h' ?_
    rw [← proj]
    rw [← rotate_turns,(ht y).1,← eq,link]
  rintro t' ⟨_,eq⟩
  exact funext fun y => lift_unique ((eq y).1.trans (ht y).1.symm) ((eq y).2.trans (ht y).2.symm)

def mapStabilizer (p : Labelled m r) :
    MulAction.stabilizer (Twisted m r) p →* MulAction.stabilizer (Gauge m r) p.proj where
  toFun t := ⟨turns m r t.val,by
    change rotate _ p.proj = p.proj
    rw [rotate_turns,MulAction.mem_stabilizer_iff.mp t.property]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def stabilizerEquiv (p : Labelled m r) :
    MulAction.stabilizer (Twisted m r) p ≃* MulAction.stabilizer (Gauge m r) p.proj :=
  MulEquiv.ofBijective (mapStabilizer p) (by
    constructor
    · intro a b eq
      exact Subtype.ext (lift_unique (p:=p) (congrArg Subtype.val eq)
        ((MulAction.mem_stabilizer_iff.mp a.property).trans
          (MulAction.mem_stabilizer_iff.mp b.property).symm))
    intro u
    obtain ⟨t,ht,_⟩ := lift_arrow p p u.val u.property
    exact ⟨⟨t,ht.2⟩,Subtype.ext ht.1⟩)

end LeanK6.Divisibility.Moduli
end
