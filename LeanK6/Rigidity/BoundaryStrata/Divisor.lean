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

public import LeanK6.Rigidity.BoundaryStrata.Nodes
public import LeanK6.Moduli.Stacks.DisjointUnions.Family
public import LeanK6.Rigidity.DiskTransport.Smooth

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

abbrev components (r : ℕ) [NeZero r] : Partition n → Atlas :=
  fun j => (Partitions.cut e j).atlas r

abbrev divisor (r : ℕ) [NeZero r] : Atlas := Coproduct.atlas (components e r)

def normalize (r : ℕ) [NeZero r] : (divisor e r).Orb ⥤ (rootAtlas m r).Orb :=
  Coproduct.combine (components e r) (fun j => inclusion e j r)

def forgetNode (y : (divisor e r).Obj) : Stable m r := y.2.val.val

theorem on_points (y : (divisor e r).Obj) :
    (normalize e r).obj ((divisor e r).vertex y) = rootPoint (forgetNode e y) := rfl

theorem on_component :
    Coproduct.embed (components e r) d ⋙ normalize e r = inclusion e d r :=
  Coproduct.embed_combine (components e r) (fun j => inclusion e j r) d

abbrev Incidence (x : Stable m r) :=
  {d : Partition n // Moduli.forget x ∈ (Partitions.cut e d).divisor}

def chartFiber (x : Stable m r) :
    {y : (divisor e r).Obj // forgetNode e y = x} ≃ Incidence e x where
  toFun y := ⟨y.val.1,Eq.mp (congrArg (fun t =>
    Moduli.forget t ∈ (Partitions.cut e y.val.1).divisor) y.property) y.val.2.val.property⟩
  invFun d := ⟨⟨d.val,⟨⟨x,d.property⟩⟩⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨d,⟨⟨y,h⟩⟩⟩,e⟩
    change y = x at e
    subst y
    rfl
  right_inv _ := rfl

def branches (x : Stable m r) : Incidence e x ≃ (reconstruct x).Node where
  toFun d := Cut.strand (Partitions.cut e d.val) d.property
  invFun v := ⟨(Partitions.equivalence e).symm (Moduli.Tree.cut v),by
    rw [← Partitions.equivalence_cut,Equiv.apply_symm_apply]
    exact v.val.property⟩
  left_inv d := by
    apply Subtype.ext
    change (Partitions.equivalence e).symm (Partitions.cut e d.val) = d.val
    rw [← Partitions.equivalence_cut,Equiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change (Partitions.cut e ((Partitions.equivalence e).symm (Moduli.Tree.cut v))).val = v.val.val
    rw [← Partitions.equivalence_cut,Equiv.apply_symm_apply]
    rfl

def fiber (x : Stable m r) :
    {y : (divisor e r).Obj // forgetNode e y = x} ≃ (reconstruct x).Node :=
  (chartFiber e x).trans (branches e x)

theorem image (x : Stable m r) :
    x ∈ Set.range (forgetNode (r:=r) e) ↔ x ∉ Set.range Roots.toStable := by
  rw [Collar.smooth_iff]
  constructor
  · rintro ⟨y,rfl⟩ h
    let V := fiber e (forgetNode e y) ⟨y,rfl⟩
    exact V.property (h _ V.val.property)
  intro h
  push Not at h
  obtain ⟨S,u,v⟩ := h
  obtain ⟨y,k⟩ := (fiber e x).symm ⟨⟨S,u⟩,v⟩
  exact ⟨y,k⟩

theorem distinct {i j : Partition n} {x : (components e r i).Orb} {y : (components e r j).Orb}
    (p : (Coproduct.embed (components e r) i).obj x ⟶
      (Coproduct.embed (components e r) j).obj y) : i = j :=
  Coproduct.same_index (components e r) p

def localBranches {x : Stable m r} {C : Moduli.Tree m} (h : x ∈ C.vicinity) :
    {y : (divisor e r).Obj // forgetNode e y = x} ≃
      {d : Partition n // (Partitions.cut e d).sectionRoot C x = 0} :=
  (chartFiber e x).trans (Equiv.subtypeEquiv (Equiv.refl _) fun d =>
    (Partitions.cut e d).local_equation h)

theorem component_zero (E : LocalSystem (rootAtlas m r).Orb) (a : E.H) :
    (E.pull (normalize e r)).pullH (Coproduct.embed (components e r) d)
      (E.pullH (normalize e r) a) = 0 ↔ E.pullH (inclusion e d r) a = 0 := by
  rw [← pull_composite]
  exact Iff.of_eq (congrArg (fun F => E.pullH F a = 0) (on_component (r:=r) e d))

theorem zero_iff (E : LocalSystem (rootAtlas m r).Orb) (a : E.H) :
    E.pullH (normalize e r) a = 0 ↔ ∀ d : Partition n, E.pullH (inclusion e d r) a = 0 := by
  constructor
  · intro h d
    rw [← component_zero e d,h,map_zero]
  intro h
  apply Coproduct.class_ext (components e r) (E.pull (normalize e r))
  intro d
  rw [map_zero,component_zero]
  exact h d

end LeanK6.Divisibility.RootForms.Normalization
end
