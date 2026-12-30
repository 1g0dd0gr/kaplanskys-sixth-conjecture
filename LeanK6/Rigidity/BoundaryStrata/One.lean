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

public import LeanK6.Rigidity.BoundaryStrata.Branches
public import LeanK6.Rigidity.BoundaryStrata.Proper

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

def single (x : Stable m r) : Prop := ∃! _v : (reconstruct x).Node, True

theorem single_iff (x : Stable m r) :
    single x ↔ ∃! y : (divisor e r).Obj, forgetNode e y = x := by
  constructor
  · rintro ⟨V,-,h⟩
    let y := (fiber e x).symm V
    refine ⟨y.val,y.property,fun z hz => ?_⟩
    have k : (⟨z,hz⟩ : {y : (divisor e r).Obj // forgetNode e y = x}) = y :=
      (fiber e x).injective ((h _ trivial).trans ((fiber e x).apply_symm_apply V).symm)
    exact congrArg Subtype.val k
  rintro ⟨y,hy,u⟩
  refine ⟨fiber e x ⟨y,hy⟩,trivial,fun V _ => ?_⟩
  apply (fiber e x).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (u _ ((fiber e x).symm V).property)

theorem single_object (x : (rootAtlas m r).Obj) :
    single x.val ↔ ∃! y, (projection e r).base.obj y = x := by
  rw [single_iff e x.val]
  exact existsUnique_congr (fun y =>
    ⟨fun h => congrArg Action.Chart.mk h,fun h => congrArg Action.Chart.val h⟩)

abbrev ordinary (m r : ℕ) [NeZero r] : Set (rootAtlas m r).Obj := {x | single x.val}

abbrev regularPart (r : ℕ) [NeZero r] : Set (divisor e r).Obj :=
  (projection e r).base.obj ⁻¹' ordinary m r

theorem nearby_single {x y : Stable m r} (h : single x) (n : y ∈ (reconstruct x).vicinity)
    (v : (reconstruct y).Node) : single y := by
  let S := reconstruct x
  have i : (reconstruct y).vertices ⊆ S.vertices := n
  let f : (reconstruct y).Node → S.Node := fun z => ⟨⟨_,i z.val.property⟩,z.property⟩
  obtain ⟨V,-,u⟩ := h
  refine ⟨v,trivial,fun w _ => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun b : S.Node => b.val.val) ((u (f w) trivial).trans (u (f v) trivial).symm)

theorem regular_open : IsOpen (regularPart e r) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  let x := forgetNode e z
  let f : (divisor e r).Obj → Stable m r := forgetNode e
  have cf : Continuous f := (Action.chartHomeo (rooted m r)).continuous.comp
    (projection e r).objects
  exact ⟨f ⁻¹' (reconstruct x).vicinity,fun y hy =>
    nearby_single (x:=x) (y:=f y) hz hy (fiber e (f y) ⟨y,rfl⟩),
    (reconstruct x).vicinity_open.preimage cf,
    Moduli.Tree.vicinity_self (reconstruct_coord x).symm⟩

theorem single_bijective :
    Function.Bijective ((ordinary m r).restrictPreimage (projection e r).base.obj) := by
  constructor
  · intro u v h
    obtain ⟨z,-,g⟩ := (single_object e ((projection e r).base.obj u.val)).mp u.property
    apply Subtype.ext
    have h₁ : (projection e r).base.obj v.val = (projection e r).base.obj u.val :=
      congrArg (fun x : ordinary m r => x.val) h.symm
    exact (g u.val rfl).trans (g v.val h₁).symm
  intro x
  obtain ⟨y,hy,-⟩ := (single_object e x.val).mp x.property
  have u : (projection e r).base.obj y ∈ ordinary m r := by rw [hy]; exact x.property
  exact ⟨⟨y,u⟩,Subtype.ext hy⟩

def overOrdinary : regularPart e r ≃ₜ ordinary m r := by
  let h := (proper e (r:=r)).restrictPreimage (ordinary m r)
  exact (Equiv.ofBijective _ (single_bijective (r:=r) e)).toHomeomorphOfContinuousClosed
    h.continuous h.isClosedMap

theorem overOrdinary_val (y : regularPart e r) :
    (overOrdinary e y).val = (projection e r).base.obj y.val := rfl

theorem regular_arrow {u v : (divisor e r).Obj} (h : u ∈ regularPart e r)
    (g : (projection e r).base.obj u ⟶ (projection e r).base.obj v) :
    ∃! f : u ⟶ v, (projection e r).base.map f = g := by
  apply (lift_iff e g).mpr
  have a : Moduli.forget (forgetNode e v) = Moduli.forget (forgetNode e u) :=
    orbit_iff.mp ⟨g.val,g.property⟩
  have w : Moduli.forget (forgetNode e u) ∈ (Partitions.cut e v.1).divisor := by
    rw [← a]
    exact v.2.val.property
  let y : (divisor e r).Obj := ⟨v.1,⟨⟨forgetNode e u,w⟩⟩⟩
  obtain ⟨z,-,g⟩ := (single_iff e (forgetNode e u)).mp h
  change u.1 = y.1
  exact congrArg (fun t : (divisor e r).Obj => t.1) ((g u rfl).trans (g y rfl).symm)

end LeanK6.Divisibility.RootForms.Normalization
end
