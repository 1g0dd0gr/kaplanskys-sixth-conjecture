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

public import LeanK6.Moduli.Stacks.StackMaps.Morphism
public import LeanK6.Moduli.Stacks.Presentations.Proper
public import LeanK6.Moduli.Stacks.EtaleCharts.Prod
public import LeanK6.Moduli.Stacks.ChartMaps.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

theorem Smooth.exists_simple {X : Affine} {n : ℕ} (s : Smooth X n)
    {M : Type} [TopologicalSpace M] (h : M ≃ₜ X.C) (x : M) {V : Set M} (hv : V ∈ 𝓝 x) :
    ∃ U : Set M, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V := by
  let c := s.chart (h x)
  let e := c.e.transHomeomorph h.symm
  have src : 0 ∈ e.source := c.source
  have cen : e 0 = x := (congrArg h.symm c.centre).trans (h.symm_apply_apply x)
  have near : e ⁻¹' V ∈ 𝓝 0 := (e.continuousAt src).preimage_mem_nhds (by rwa [cen])
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds src) near)
  let T := Metric.ball (0 : CoordSpace n) r
  have inc : T ⊆ e.source := sub.trans inter_subset_left
  refine ⟨e '' T,⟨0,Metric.mem_ball_self pos,cen⟩,
    e.isOpen_image_of_subset_source Metric.isOpen_ball inc,?_,?_⟩
  · have : ContractibleSpace T := (convex_ball (0 : CoordSpace n) r).contractibleSpace
      ⟨0,Metric.mem_ball_self pos⟩
    have emb : IsEmbedding (T.domRestrict e) :=
      e.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion inc)
    rw [← range_domRestrict]
    exact emb.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  · exact Set.image_subset_iff.mpr (sub.trans inter_subset_right)

namespace Morphism

variable {A D Z : Presentation}

def base (A D : Presentation) : (A.Obj × D.Obj) ≃ₜ (A.U.prod D.U).C :=
  (A.point.prodCongr D.point).trans (Affine.homeo A.U D.U).symm

theorem base_eq (x : A.Obj × D.Obj) :
    base A D x = Affine.pair (A.point x.1) (D.point x.2) := rfl

variable (f : Morphism A D Z)

def lift (i : A.Obj × D.Obj) : f.W.C := (f.cover (base A D i)).choose

theorem lift_eq (i : A.Obj × D.Obj) : f.p.map (f.lift i) = base A D i :=
  (f.cover (base A D i)).choose_spec

def branch (i : A.Obj × D.Obj) : EtaleInverse f.p (f.lift i) :=
  f.hp.branch f.hW (A.objects.prod D.objects) (f.lift i)

theorem domain (i : A.Obj × D.Obj) :
    ∃ U : Set (A.Obj × D.Obj), i ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧
      U ⊆ base A D ⁻¹' (f.branch i).e.target := by
  refine (A.objects.prod D.objects).exists_simple (base A D) i
    (((f.branch i).e.open_target.preimage (base A D).continuous).mem_nhds ?_)
  change base A D i ∈ (f.branch i).e.target
  exact f.lift_eq i ▸ (f.branch i).target

def U (i : A.Obj × D.Obj) : Set (A.Obj × D.Obj) := (f.domain i).choose

theorem mem (i : A.Obj × D.Obj) : i ∈ f.U i := (f.domain i).choose_spec.1

theorem op (i : A.Obj × D.Obj) : IsOpen (f.U i) := (f.domain i).choose_spec.2.1

theorem simple (i : A.Obj × D.Obj) : SimplyConnectedSpace (f.U i) :=
  (f.domain i).choose_spec.2.2.1

theorem inside {i x : A.Obj × D.Obj} (hx : x ∈ f.U i) :
    base A D x ∈ (f.branch i).e.target := (f.domain i).choose_spec.2.2.2 hx

def sectionAt (i : A.Obj × D.Obj) : C(f.U i,f.W.C) where
  toFun x := (f.branch i).e.symm (base A D x.val)
  continuous_toFun := (f.branch i).e.continuousOn_symm.comp_continuous
    ((base A D).continuous.comp continuous_subtypeVal) (fun x => f.inside x.property)

theorem section_eq {i x : A.Obj × D.Obj} (hx : x ∈ f.U i) :
    f.p.map (f.sectionAt i ⟨x,hx⟩) = base A D x := (f.branch i).right (f.inside hx)

def obj (i : A.Obj × D.Obj) : C(f.U i,Z.Obj) where
  toFun x := Z.point.symm (f.z.map (f.sectionAt i x))
  continuous_toFun := Z.point.symm.continuous.comp (f.z.continuous.comp (f.sectionAt i).continuous)

theorem obj_eq (i : A.Obj × D.Obj) (x : f.U i) :
    Z.point (f.obj i x) = f.z.map (f.sectionAt i x) := rfl

end Morphism
end LeanK6.Divisibility.Algebraic
end
