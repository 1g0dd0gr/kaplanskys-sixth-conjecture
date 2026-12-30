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

public import LeanK6.Rigidity.BoundaryForms.Forms
public import LeanK6.Rigidity.BoundaryForms.Zero
public import LeanK6.Moduli.Stacks.Orbifolds.Lemma41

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
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace Slice

variable {m n l r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {hl : 2 ≤ l}
    {f : Twisted m r →* Twisted n r} {g : Twisted n r →* Twisted l r} (F : Slice hm hn f)

variable (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (a : L.H)

def target (x : Stable m r) : Stable n r := (F.lift (pick x)).proj

def tangent (x : Stable m r) : (stack r hm).K.E →L[ℝ] (stack r hn).K.E :=
  (fromLift hn (F.lift (pick x))).toContinuousLinearMap.comp (F.direction (pick x))

def pullValue (w : Form hn L) (x : Stable m r) (v : (stack r hm).K.E) :
    L.fiber (F.base.obj (rootPoint x)) :=
  (L.pull F.base).parallel (bridge x) (L.T (F.compare (pick x)) (w (F.target x) (F.tangent x v)))

def pullLinear (w : Form hn L) : Form hm (L.pull F.base) := fun x =>
  letI := Module.restrictScalars ℝ ℂ (L.fiber (rootPoint (F.target x)))
  letI := IsScalarTower.restrictScalars ℝ ℂ (L.fiber (rootPoint (F.target x)))
  letI := Module.restrictScalars ℝ ℂ (L.fiber (F.base.obj (rootPoint x)))
  letI := IsScalarTower.restrictScalars ℝ ℂ (L.fiber (F.base.obj (rootPoint x)))
  let b := ((L.pull F.base).parallel (bridge x)).toLinearMap.comp (L.T (F.compare (pick x)))
  (b.restrictScalars ℝ).comp ((w (F.target x)).comp (F.tangent x).toLinearMap)

theorem pullLinear_apply (w : Form hn L) (x : Stable m r) (v : (stack r hm).K.E) :
    F.pullLinear L w x v = F.pullValue L w x v := rfl

include ss

theorem pullValue_eq (x : Stable m r) (v : (stack r hm).K.E) :
    F.pullValue L (baseField hn L a) x v =
      baseField hm (L.pull F.base) (L.pullH F.base a) x v := by
  change (L.pull F.base).parallel (bridge x) (L.T (F.compare (pick x))
    (baseField hn L a (F.lift (pick x)).proj
      (fromLift hn (F.lift (pick x)) (F.direction (pick x) v)))) = _
  rw [field_lift hn L ss a,F.derivative_compare L ss a,L.T_parallel]
  rfl

theorem pullValue_zero :
    (∀ x v, F.pullValue L (baseField hn L a) x v = 0) ↔ L.pullH F.base a = 0 := by
  rw [← field_class_iff hm (L.pull F.base) (F.admissible.semisimple L ss)]
  constructor
  · intro h
    funext x
    exact LinearMap.ext fun v => (F.pullValue_eq L ss a x v).symm.trans (h x v)
  · intro h x v
    rw [F.pullValue_eq L ss a x v,h]
    rfl

theorem pull_derivative {γ : C(ℝ,Labelled m r)} {v : (stack r hm).K.E} (h : Line hm γ v) :
    HasValue (Atlas.primitive (A:=rootAtlas m r) L ((rootCanonical hn).lift L ss a)
      F.base (project γ))
      (F.pullValue L (baseField hn L a) (γ 0).proj (fromLift hm (γ 0) v)) := by
  rw [F.pullValue_eq L ss a,field_lift hm _ (F.admissible.semisimple L ss)]
  exact derivative_pull hm L ss a F.admissible h

end Slice

namespace Gluing

variable {D : Type} [Groupoid.{0} D] {m n r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n}
    {f : Twisted m r →* Twisted n r} (U : Gluing D hm hn f)
    (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (a : L.H)

def applyFlat (hm : 2 ≤ m) {M N : LocalSystem (rootAtlas m r).Orb}
    (P : M.Flat N) (w : Form hm M) : Form hm N := fun x =>
  letI := Module.restrictScalars ℝ ℂ (M.fiber (rootPoint x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (M.fiber (rootPoint x))
  letI := Module.restrictScalars ℝ ℂ (N.fiber (rootPoint x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (N.fiber (rootPoint x))
  ((P.app (rootPoint x)).restrictScalars ℝ).comp (w x)

def canonicalForms (r : ℕ) [NeZero r] (hm : 2 ≤ m) : CanonicalForms (rootAtlas m r).Orb where
  Form := Form hm
  representative M _ b := baseField hm M b
  push Q := applyFlat hm Q
  natural := by
    intro M N Q s t b
    funext x
    exact LinearMap.ext fun v => base_push hm M s b t Q x v

def family : (canonicalForms r hm).Family D (rootAtlas n r).Orb where
  map := CanonicalForms.slices U.total
  pullback d M _ b := (U.slice d).pullLinear M (baseField hn M b)
  semisimple d M s := (U.slice d).admissible.semisimple M s
  canonical d M s b := by
    funext x
    exact LinearMap.ext fun v => (U.slice d).pullValue_eq M s b x v

include ss in
theorem lemma_4_1 {d d' : D} (γ : d ⟶ d') (x : Stable m r) (v : (stack r hm).K.E) :
    (U.slice d').pullValue L (baseField hn L a) x v =
      L.parallel ((alongPath U.total γ).app (rootPoint x))
        ((U.slice d).pullValue L (baseField hn L a) x v) := by
  have h := (U.family.lemma_4_1 L ss a γ).2.2
  exact DFunLike.congr_fun (congrFun h x) v

end Gluing


end LeanK6.Divisibility.RootForms
end
