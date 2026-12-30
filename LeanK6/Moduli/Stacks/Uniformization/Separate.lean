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

public import LeanK6.Moduli.Stacks.Uniformization.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

theorem windows (u v : Sheet o) : letI := D.top o
    ∃ U V, IsOpen U ∧ IsOpen V ∧ u ∈ U ∧ v ∈ V ∧
      ∀ g : o ⟶ o, ∀ w ∈ U, g • w ∈ V → g • u = v := by
  let _ := D.top o
  obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective u
  obtain ⟨⟨y,q⟩,rfl⟩ := arrive_surjective v
  change ∃ U V, IsOpen U ∧ IsOpen V ∧ arrive p ∈ U ∧ arrive q ∈ V ∧
      ∀ g : o ⟶ o, ∀ w ∈ U, g • w ∈ V → g • arrive p = arrive q
  by_cases h : Nonempty (A.point x ⟶ A.point y)
  · obtain ⟨a⟩ := h
    let r : o ⟶ x := q ≫ A.jump (Groupoid.inv a)
    have e : arrive r = arrive q := add_jump q _ ⟨_,rfl⟩
    rw [← e]
    exact ⟨D.patch p,D.patch r,D.open_patch _,D.open_patch _,D.in_patch _,D.in_patch _,
      fun g _ hw k => D.meet (D.move_patch p g hw) k⟩
  let f : D.E × D.E → A.Obj × A.Obj := fun z => (D.coord x z.1,D.coord y z.2)
  have cf : Continuous f :=
    ((D.coord x).continuous.comp continuous_fst).prodMk ((D.coord y).continuous.comp continuous_snd)
  have a : (0,0) ∈ f ⁻¹' {w : A.Obj × A.Obj | Nonempty (w.1 ⟶ w.2)}ᶜ := by
    change ¬ Nonempty (D.c _ 0 ⟶ D.c _ 0)
    rwa [D.centre,D.centre]
  obtain ⟨U,V,hu,s,hv,t,inc⟩ :=
    mem_nhds_prod_iff'.mp ((D.separated.isOpen_compl.preimage cf).mem_nhds a)
  refine ⟨D.axis p '' (U ∩ D.domain x),D.axis q '' (V ∩ D.domain y),
    D.image _ _ inter_subset_right (hu.inter isOpen_ball),
    D.image _ _ inter_subset_right (hv.inter isOpen_ball),
    ⟨0,⟨s,D.zero x⟩,D.axis_zero p⟩,⟨0,⟨t,D.zero y⟩,D.axis_zero q⟩,?_⟩
  rintro g _ ⟨z,⟨hz,_⟩,rfl⟩ ⟨w,⟨hw,_⟩,he⟩
  rw [D.shift] at he
  obtain ⟨b,_⟩ := (same_iff _ _).mp he.symm
  exact False.elim (inc (a:=(z,w)) ⟨hz,hw⟩ ⟨b⟩)

theorem hausdorff (o : A.Orb) : letI := D.top o; T2Space (Sheet o) := by
  let _ := D.top o
  constructor
  intro u v h
  obtain ⟨U,V,hu,hv,a,b,k⟩ := D.windows u v
  refine ⟨U,V,hu,hv,a,b,disjoint_left.mpr ?_⟩
  intro w s t
  exact h (by simpa only [one_smul] using k 1 w s (by simpa only [one_smul] using t))

include D in
theorem movers (u v : Sheet o) : {g : o ⟶ o | g • u = v}.Finite := by
  by_cases h : ∃ g : o ⟶ o, g • u = v
  · obtain ⟨g,rfl⟩ := h
    refine ((D.stabilizer_finite u).image (g * ·)).subset ?_
    intro f hf
    exact ⟨g⁻¹ * f,by change (g⁻¹ * f) • u = u; rw [mul_smul,show f • u = g • u from hf,inv_smul_smul],
      mul_inv_cancel_left g f⟩
  exact finite_empty.subset (fun g hg => False.elim (h ⟨g,hg⟩))


theorem proper (K : Set (Sheet o)) (h : letI := D.top o; IsCompact K) :
    {g : o ⟶ o | ∃ p ∈ K, g • p ∈ K}.Finite := by
  let _ := D.top o
  change IsCompact K at h
  choose U V op oq a b k using fun w : Sheet o × Sheet o => D.windows w.1 w.2
  obtain ⟨s,sub⟩ := (h.prod h).elim_finite_subcover (fun w => U w ×ˢ V w)
    (fun w => (op w).prod (oq w)) (fun w _ => mem_iUnion.mpr ⟨w,a w,b w⟩)
  refine (s.finite_toSet.biUnion (fun w _ => D.movers w.1 w.2)).subset ?_
  rintro g ⟨p,hp,t⟩
  obtain ⟨w,s',j⟩ := mem_iUnion₂.mp (sub (a:=(p,g • p)) ⟨hp,t⟩)
  exact mem_iUnion₂.mpr ⟨w,s',k w g p j.1 j.2⟩

end Normal

end LeanK6.Divisibility.Uniformization
end

