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

public import LeanK6.Rigidity.BoundaryStrata.One

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Normalization
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold Cochain Canonical Harmonic
open Moduli.Partitions Moduli.Grafted
open LeanK6.PeriodMaps.Sphere.Geo
open scoped CategoryTheory.Prod
open scoped Classical

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)

open Topology Filter

variable {x : Stable m r} {C : Moduli.Tree m} (c : Moduli.Chart C x)

theorem one_plane {V : C.Node} (p : Plane c V)
    (h : ∀ W : C.Node, W ≠ V → p.val.val.2 W ≠ 0) :
    branch e hm c ⟨V,p⟩ ∈ regularPart e r := by
  let q := branch e hm c ⟨V,p⟩
  let y : c.U := ⟨forgetNode e q,(coordinates e hm c ⟨V,p⟩).property⟩
  have u : c.param hm y = p.val := coordinates_param e hm c ⟨V,p⟩
  have v := (c.param_divisor hm y V).mp (by rw [u]; exact p.property)
  let w : (reconstruct y.val).Node := ⟨⟨_,v⟩,V.property⟩
  have i : (reconstruct y.val).vertices ⊆ C.vertices := c.small (c.sub y.property)
  refine ⟨w,trivial,fun W _ => ?_⟩
  let A : C.Node := ⟨⟨_,i W.val.property⟩,W.property⟩
  have t := (c.param_divisor hm y A).mpr W.val.property
  rw [u] at t
  have a : A = V := by by_contra ne; exact h A ne t
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun B : C.Node => B.val.val) a

theorem dense_plane (V : C.Node) {U : Set (Plane c V)} (o : IsOpen U) (p : Plane c V)
    (hp : p ∈ U) :
    ∃ q ∈ U, ∀ W : C.Node, W ≠ V → (q : Plane c V).val.val.2 W ≠ 0 := by
  let g : ℂ → C.Data := fun t =>
    (p.val.val.1,fun W => if W = V then 0 else if p.val.val.2 W = 0 then t else p.val.val.2 W)
  have hg : Continuous g := by
    refine continuous_const.prodMk (continuous_pi fun W => ?_)
    by_cases h : W = V
    · simp only [ite_eq_left h]
      exact continuous_const
    simp only [ite_eq_right h]
    by_cases k : p.val.val.2 W = 0
    · simp only [ite_eq_left k]
      exact continuous_id
    simp only [ite_eq_right k]
    exact continuous_const
  have g0 : g 0 = p.val.val := by
    refine Prod.ext rfl (funext fun W => ?_)
    dsimp only [g]
    split
    · subst W; exact p.property.symm
    split
    · exact Eq.symm ‹_›
    rfl
  obtain ⟨D,hD,eD⟩ := isOpen_induced_iff.mp o
  obtain ⟨T,hT,eT⟩ := isOpen_induced_iff.mp hD
  have hpT : p.val.val ∈ T := by
    rw [← eD,← eT] at hp
    exact hp
  have a : ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ c.domain ∩ T :=
    (hg.continuousAt.eventually ((c.domain_open.inter hT).eventually_mem
      (show g 0 ∈ _ by rw [g0]; exact ⟨p.val.property,hpT⟩))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,k⟩,ne⟩ := (a.and eventually_mem_nhdsWithin).exists
  let q : Plane c V := ⟨⟨g t,ht⟩,by simp [g]⟩
  refine ⟨q,?_,fun W w => ?_⟩
  · rw [← eD,← eT]; exact k
  change (if W = V then 0 else if p.val.val.2 W = 0 then t else p.val.val.2 W) ≠ 0
  rw [ite_eq_right w]
  split
  · exact ne
  assumption

include hm in
theorem regular_dense : Dense (regularPart e r) := by
  intro z
  rw [mem_closure_iff]
  intro U o hu
  let y := forgetNode e z
  let C := reconstruct y
  obtain ⟨c⟩ := Moduli.chart_exists (x:=y) (C:=C) (reconstruct_coord y).symm
  obtain ⟨⟨V,p⟩,a⟩ := (coordinates e hm c).surjective ⟨z,c.center⟩
  let f : Plane c V → (divisor e r).Obj := fun q => branch e hm c ⟨V,q⟩
  have hf : Continuous f :=
    (continuous_subtypeVal.comp (coordinates e hm c).continuous).comp continuous_sigmaMk
  have b : f p = z := congrArg Subtype.val a
  obtain ⟨q,hq,g⟩ := dense_plane c V (hf.isOpen_preimage _ o) p (show f p ∈ U from b.symm ▸ hu)
  exact ⟨f q,hq,one_plane e hm c q g⟩

abbrev Boundary (m r : ℕ) [NeZero r] : Set (rootAtlas m r).Obj :=
  {x | x.val ∉ Set.range Roots.toStable}

def boundaryMap : C((divisor e r).Obj,Boundary m r) := ⟨
  fun y => ⟨(projection e r).base.obj y,(image_iff e _).mp ⟨_,rfl⟩⟩,
  (projection e r).objects.subtype_mk _⟩

theorem boundary_onto : Function.Surjective (boundaryMap e (r:=r)) := by
  intro x
  obtain ⟨y,hy⟩ := (image_iff e x.val).mpr x.property
  exact ⟨y,Subtype.ext hy⟩

abbrev simplePart (m r : ℕ) [NeZero r] : Set (Boundary m r) := {x | single x.val.val}

theorem simple_open : IsOpen (simplePart m r) := by
  let e : m+1=m+1 := rfl
  have : CompactSpace (divisor e r).Obj := compact_divisor e r
  have : T2Space (rooted m r).space := inferInstanceAs (T2Space (Stable m r))
  have : T2Space (rootAtlas m r).Obj := (Action.chartHomeo (rooted m r)).symm.t2Space
  let f := boundaryMap e (r:=r)
  have h := f.continuous.isProperMap.isClosedMap.isQuotientMap f.continuous (boundary_onto e)
  exact h.isCoinducing.isOpen_preimage.mp (regular_open e)

include hm in
theorem simple_dense : Dense (simplePart m r) := by
  let e : m+1=m+1 := rfl
  have h := (boundary_onto (r:=r) e).denseRange.dense_image (boundaryMap e).continuous
    (regular_dense e hm)
  apply h.mono
  rintro _ ⟨_,u,rfl⟩
  exact u

end LeanK6.Divisibility.RootForms.Normalization
end
