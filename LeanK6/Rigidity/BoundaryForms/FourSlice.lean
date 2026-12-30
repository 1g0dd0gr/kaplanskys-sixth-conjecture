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

public import LeanK6.Rigidity.BoundaryForms.Geometric
public import LeanK6.Rigidity.BoundaryStrata.Terminal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open scoped CategoryTheory.Prod

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
local notation "ht" => Nat.le_succ 2
local notation "U" => centralFamily ht hi r

def FourFormZero : Prop :=
  ∀ (d : Complements C T 3 i r) (x : Stable 3 r) (v : (stack r ht).K.E),
    ((U).slice d).pullValue (orderedSystem D ht hi c)
      (baseField (arity ht hi) (orderedSystem D ht hi c) (orderedClass D ht hi c)) x v = 0

include sem in
theorem FourFormZero.from_one (d : Complements C T 3 i r)
    (h : ∀ x v, ((U).slice d).pullValue (orderedSystem D ht hi c)
      (baseField (arity ht hi) (orderedSystem D ht hi c) (orderedClass D ht hi c)) x v = 0) :
    FourFormZero D i hi c := by
  intro d' x v
  obtain ⟨γ⟩ := Slots.joined _ d d'
  have tt := semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  rw [(U).lemma_4_1 _ tt _ γ x v,h,map_zero]

def FourSliceZero : Prop :=
  ∀ (d : Complements C T 3 i r) (x y : (rootAtlas 3 r).Orb) (b : x ⟶ y),
    (orderedPeriods D sem ht hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d)) = 0

theorem FourSliceZero.from_one (d : Complements C T 3 i r)
    (h : ∀ (x y : (rootAtlas 3 r).Orb) (b : x ⟶ y),
      (orderedPeriods D sem ht hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d)) = 0) :
    FourSliceZero D sem i hi c := by
  intro d' x y b
  obtain ⟨γ⟩ := Slots.joined _ d d'
  rw [central_path D sem ht hi c γ b,h,map_zero]

def FourTerminalZero : Prop :=
  ∀ (d : Complements C T 3 i r), Strata.Terminal (U) d →
    ∀ (x y : (rootAtlas 3 r).Orb) (b : x ⟶ y),
      (orderedPeriods D sem ht hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d)) = 0

theorem terminal_exists (r : ℕ) [NeZero r] :
    ∃ d : Complements C T 3 i r, Strata.Terminal (centralFamily ht hi r) d := by
  let d := Strata.disks (cut C T 3 i) 3 r
  have q := Strata.disks_rigid (cut C T 3 i) 3 r
  refine ⟨d,?_⟩
  unfold centralFamily
  exact Strata.terminal _ _ _ q

theorem FourSliceZero.terminal (h : FourSliceZero D sem i hi c) : FourTerminalZero D sem i hi c :=
  fun d _ => h d

theorem FourTerminalZero.arrival (h : FourTerminalZero D sem i hi c) :
    Vanishes ht (arrival D ht hi c) (arrival_semisimple D sem ht hi c) (arrivalClass D ht hi c) := by
  obtain ⟨d,hd⟩ := terminal_exists i hi r
  intro x y b
  exact (specialize_arrow D sem ht hi c ((U).slice d) b).trans
    ((congrArg ((specialize D ht hi c ((U).slice d)).app x) (h d hd x y b)).trans (map_zero _))

theorem FourSliceZero.iff_arrival :
    FourSliceZero D sem i hi c ↔
    Vanishes ht (arrival D ht hi c) (arrival_semisimple D sem ht hi c) (arrivalClass D ht hi c) := by
  constructor
  · exact fun h => FourTerminalZero.arrival D sem i hi c (FourSliceZero.terminal D sem i hi c h)
  · intro h d x y b
    apply (specialize_bijective D ht hi c ((U).slice d) x).injective
    exact (specialize_arrow D sem ht hi c ((U).slice d) b).symm.trans
      ((h x y b).trans (map_zero _).symm)

theorem FourSliceZero.iff_forms :
    FourSliceZero D sem i hi c ↔ FourFormZero D i hi c := by
  have tt := semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  rw [FourSliceZero.iff_arrival,vanishes_iff]
  constructor
  · intro h d
    exact (((U).slice d).pullValue_zero _ tt _).mpr
      ((specialize_zero D sem ht hi c ((U).slice d)).mpr h)
  · intro h
    obtain ⟨d,_⟩ := terminal_exists i hi r
    exact (specialize_zero D sem ht hi c ((U).slice d)).mp
      ((((U).slice d).pullValue_zero _ tt _).mp (h d))

variable {D sem i hi c} (h : FourSliceZero D sem i hi c)
include h

theorem FourSliceZero.pull (F : Central ht hi r) :
    Vanishes ht ((orderedSystem D ht hi c).pull F.base)
      (F.admissible.semisimple _ (semisimple _ _ (ordered_semisimple D sem c)))
      ((orderedSystem D ht hi c).pullH F.base (orderedClass D ht hi c)) :=
  (vanishes_iff _ _ _ _).mpr ((specialize_zero D sem ht hi c F).mpr
    (((FourSliceZero.iff_arrival D sem i hi c).mp h).cl))

theorem FourSliceZero.direction (F : Central ht hi r) (p : Labelled 3 r) (v : (stack r ht).K.E) :
    orderedField D ht hi c (F.lift p) (F.direction p v) = 0 := by
  have ss := semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  exact (F.derivative_compare _ ss (orderedClass D ht hi c) p v).trans
    ((congrArg ((orderedSystem D ht hi c).parallel (F.compare p)) ((h.pull F).tangent p v)).trans
      (map_zero _))

theorem FourSliceZero.chart (F : Central ht hi r) (γ : C(ℝ,(rootAtlas 3 r).Obj)) :
    HasValue (Atlas.primitive (A:=rootAtlas 3 r) (orderedSystem D ht hi c)
      (orderedPeriods D sem ht hi c) F.base γ) 0 := by
  have q := (h.pull F).chart (A := rootAtlas 3 r) (𝟭 _) γ
  rw [F.admissible.pull _ (semisimple _ _ (ordered_semisimple D sem c))] at q
  exact q


end LeanK6.Divisibility.RootForms
end
