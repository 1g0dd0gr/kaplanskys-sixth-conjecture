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

public import LeanK6.Rigidity.BoundaryStrata.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open Topology

variable {x : Stable m r} {C : Moduli.Tree m} (c : Moduli.Chart C x)

def selector (V : C.Node) : Partition n :=
  (Partitions.equivalence e).symm (Moduli.Tree.cut V)

theorem selector_cut (V : C.Node) :
    Partitions.cut e (selector e V) = Moduli.Tree.cut V := by
  rw [← Partitions.equivalence_cut,selector,Equiv.apply_symm_apply]

theorem selector_injective : Function.Injective (selector (C:=C) e) := by
  intro V W h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun t : Cut m => t.val) ((Partitions.equivalence e).symm.injective h)

theorem in_sheet (V : C.Node) (y : c.U) :
    Moduli.forget y.val ∈ (Partitions.cut e (selector e V)).divisor ↔
      (c.param hm y).val.2 V = 0 := by
  rw [selector_cut,c.param_divisor]
  rfl

theorem selected (y : c.U) (h : Moduli.forget y.val ∈ (Partitions.cut e d).divisor) :
    ∃ V : C.Node, selector e V = d := by
  have i : (reconstruct y.val).vertices ⊆ C.vertices := c.small (c.sub y.property)
  let V := Cut.strand (Partitions.cut e d) (C:=C) (i h)
  refine ⟨V,?_⟩
  change (Partitions.equivalence e).symm (Partitions.cut e d) = d
  rw [← Partitions.equivalence_cut,Equiv.symm_apply_apply]

abbrev Plane (V : C.Node) := {p : c.domain // p.val.2 V = 0}

abbrev Planes := Σ V : C.Node, Plane c V

abbrev nearby : Set (components e r d).Obj := {z | z.val.val ∈ c.U}

def interchange : {y : c.U // Moduli.forget y.val ∈ (Partitions.cut e d).divisor} ≃ₜ
    nearby e d c where
  toFun y := ⟨⟨⟨y.val.val,y.property⟩⟩,y.val.property⟩
  invFun z := ⟨⟨z.val.val.val,z.property⟩,z.val.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous (fun y : {y : c.U // Moduli.forget y.val ∈ (Partitions.cut e d).divisor} =>
        (⟨y.val.val,y.property⟩ : (Partitions.cut e d).Stratum r)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ((Action.chartHomeo ((Partitions.cut e d).atlasCover r)).symm.continuous.comp h).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : nearby e d c => z.val.val) :=
      (Action.chartHomeo ((Partitions.cut e d).atlasCover r)).continuous.comp continuous_subtypeVal
    exact ((continuous_subtypeVal.comp h).subtype_mk _).subtype_mk _

def sheet (V : C.Node) : Plane c V ≃ₜ nearby e (selector e V) c :=
  ((c.param hm).subtype (in_sheet e hm c V)).symm.trans (interchange e (selector e V) c)

theorem nearby_open : IsOpen (nearby e d c) := by
  have h : Continuous (fun z : (components e r d).Obj => z.val.val) :=
    continuous_subtypeVal.comp (Action.chartHomeo ((Partitions.cut e d).atlasCover r)).continuous
  exact c.open_U.preimage h

def includePlane (V : C.Node) (p : Plane c V) : (components e r (selector e V)).Obj :=
  (sheet e hm c V p).val

theorem open_plane (V : C.Node) : IsOpenEmbedding (includePlane e hm c V) :=
  (nearby_open e (selector e V) c).isOpenEmbedding_subtypeVal.comp
    (sheet e hm c V).isOpenEmbedding

def separate : Planes c → (divisor e r).Obj :=
  Sigma.map (selector e) (includePlane e hm c)

theorem separate_open : IsOpenEmbedding (separate e hm c) :=
  (isOpenEmbedding_sigmaMap (selector_injective e)).mpr (open_plane e hm c)

abbrev preimage : Set (divisor e r).Obj :=
  {z | ((projection e r).base.obj z).val ∈ c.U}

theorem separate_range : Set.range (separate e hm c) = preimage e c := by
  ext z
  constructor
  · rintro ⟨⟨V,p⟩,rfl⟩
    exact (sheet e hm c V p).property
  rcases z with ⟨j,z⟩
  intro h
  obtain ⟨V,rfl⟩ := selected e j c ⟨z.val.val,h⟩ z.val.property
  obtain ⟨p,hp⟩ := (sheet e hm c V).surjective ⟨z,h⟩
  refine ⟨⟨V,p⟩,?_⟩
  exact congrArg (fun q : nearby e (selector e V) c =>
    (⟨selector e V,q.val⟩ : (divisor e r).Obj)) hp

def coordinates : Planes c ≃ₜ preimage e c :=
  (separate_open e hm c).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (separate_range e hm c))

theorem coordinates_node (p : Planes c) :
    (coordinates e hm c p).val.1 = selector e p.1 := rfl

theorem coordinates_projection (p : Planes c) :
    ((projection e r).base.obj (coordinates e hm c p).val).val =
      ((c.param hm).symm p.2.val).val := rfl

theorem coordinates_param (p : Planes c) :
    c.param hm ⟨((projection e r).base.obj (coordinates e hm c p).val).val,
      (coordinates e hm c p).property⟩ = p.2.val :=
  (c.param hm).apply_symm_apply _

theorem coordinates_power (p : Planes c) (W : C.Node) :
    p.2.val.val.2 W ^ r = C.normals
      (Moduli.forget ((projection e r).base.obj (coordinates e hm c p).val).val) W := by
  have h := c.param_power hm ⟨_,(coordinates e hm c p).property⟩ W
  rw [coordinates_param] at h
  exact h

end LeanK6.Divisibility.RootForms.Normalization
end
