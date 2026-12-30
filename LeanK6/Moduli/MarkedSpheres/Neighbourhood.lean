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

public import LeanK6.Moduli.MarkedSpheres.Fibers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

structure Chart {m r : ℕ} [NeZero r] (C : Tree m) (x : Stable m r) where
  represents : project x = C.coord
  K : Set (Stable m r)
  compact : IsCompact K
  small : K ⊆ C.vicinity
  separate : ∀ g : Gauge m r, ∀ y ∈ K, rotate g y ∈ K → rotate g x = x
  U : Set (Stable m r)
  open_U : IsOpen U
  center : x ∈ U
  sub : U ⊆ K
  stable : ∀ g : Gauge m r, rotate g x = x → ∀ y ∈ U, rotate g y ∈ U

theorem slicing {X G : Type*} [TopologicalSpace X] [T2Space X] [Group G] [Finite G]
    [MulAction G X] [ContinuousConstSMul G X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ g : G, ∀ y ∈ U, g • y ∈ U → g • x = x := by
  have aux (g : G) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g • y ∈ V → g • x = x := by
    by_cases h : g • x = x
    · exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ _ => h⟩
    obtain ⟨V,W,oV,oW,gv,hx,d⟩ := t2_separation h
    exact ⟨W ∩ (fun y => g • y) ⁻¹' V,oW.inter (oV.preimage (continuous_const_smul g)),
      ⟨hx,gv⟩,fun _ hy hg => False.elim (Set.disjoint_left.mp d hy.2 hg.1)⟩
  choose V o h e using aux
  exact ⟨⋂ g, V g,isOpen_iInter_of_finite o,Set.mem_iInter.mpr h,fun g y hy hg =>
    e g y (Set.mem_iInter.mp hy g) (Set.mem_iInter.mp hg g)⟩

variable [NeZero r] {x : Stable m r} {C : Tree m}

theorem invariant_interior {X G : Type*} [TopologicalSpace X] [Group G] [Finite G]
    [MulAction G X] [ContinuousConstSMul G X] {x : X} {K : Set X} (hk : x ∈ interior K) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ K ∧
      ∀ g : G, g • x = x → ∀ y ∈ U, g • y ∈ U := by
  let H := MulAction.stabilizer G x
  let U := ⋂ a : H, (fun y : X => a.val • y) ⁻¹' interior K
  have sub : U ⊆ K := by
    intro y hy
    have t : (1 : G) • y ∈ interior K := Set.mem_iInter.mp hy (1 : H)
    rw [one_smul] at t
    exact interior_subset t
  refine ⟨U,isOpen_iInter_of_finite (fun a => isOpen_interior.preimage (continuous_const_smul a.val)),
    Set.mem_iInter.mpr (fun a => ?_),sub,?_⟩
  · change a.val • x ∈ interior K
    rw [MulAction.mem_stabilizer_iff.mp a.property]
    exact hk
  intro g fix y hy
  refine Set.mem_iInter.mpr fun a => ?_
  change a.val • (g • y) ∈ interior K
  rw [← mul_smul]
  exact Set.mem_iInter.mp hy (a * ⟨g,fix⟩)

theorem chart_exists (e : project x = C.coord) : Nonempty (Chart C x) := by
  obtain ⟨V,oV,hV,sep⟩ := slicing (G:=Gauge m r) x
  obtain ⟨K,k,hk,s⟩ := exists_compact_subset (oV.inter (C.vicinity_open (r:=r)))
    ⟨hV,Tree.vicinity_self e⟩
  obtain ⟨U,o,h,sub,stable⟩ := invariant_interior (G:=Gauge m r) hk
  exact ⟨⟨e,K,k,fun _ hy => (s hy).2,fun g y hy gy => sep g y (s hy).1 (s gy).1,
    U,o,h,sub,stable⟩⟩

theorem forget_open : IsOpenMap (forget (m:=m) (r:=r)) := by
  intro U hU
  apply (quotient (m:=m) (r:=r)).isCoinducing.isOpen_preimage.mp
  rw [show forget ⁻¹' (forget '' U) = ⋃ g : Gauge m r, (fun y : Stable m r => g • y) '' U from ?_]
  · exact isOpen_iUnion fun g => isOpenMap_smul g U hU
  ext x
  simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion,← orbit_iff]
  exact ⟨fun ⟨y,h,g,e⟩ => ⟨g,y,h,e⟩,fun ⟨g,y,h,e⟩ => ⟨y,h,g,e⟩⟩

end LeanK6.Divisibility.Moduli
end
