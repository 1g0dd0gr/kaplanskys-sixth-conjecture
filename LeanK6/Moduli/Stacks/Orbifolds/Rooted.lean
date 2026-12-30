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

public import LeanK6.Moduli.MarkedSpheres.Families
public import LeanK6.Moduli.Stacks.Orbifolds.Spheres
public import LeanK6.Moduli.Stacks.Orbifolds.ActionMap
public import LeanK6.Moduli.Stacks.Orbifolds.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r]

abbrev rootAtlas (m r : ℕ) [NeZero r] : Atlas := Action.atlas (rooted m r)

def rootPoint (x : Stable m r) : (rootAtlas m r).Orb :=
  (rootAtlas m r).vertex (⟨x⟩ : Action.Chart (rooted m r))

def rootProjection (m r : ℕ) [NeZero r] : Atlas.Map (sphereAtlas m r) (rootAtlas m r) :=
  Action.continuousMap (A := labelled m r) (B := rooted m r) comparisonMap (projection_covering (m := m) (r := r)).continuous

theorem root_family {Y : Type u} [TopologicalSpace Y] (g : Y → Arrow (Action.Chart (labelled m r)))
    (hs : Continuous (fun y => (g y).src)) (ht : Continuous (fun y => (g y).tgt))
    (hg : Continuous (fun y => (rootProjection m r).onArrow (g y))) : Continuous g := by
  apply (Action.continuous_arrows (labelled m r) g).mpr
  refine ⟨hs,ht,?_⟩
  let p : Y → Labelled m r := fun y => (g y).tgt.val
  let q : Y → Labelled m r := fun y => (g y).src.val
  let h : Y → Twisted m r := fun y => (g y).hom.val
  have hp : Continuous p := (Action.chartHomeo (labelled m r)).continuous.comp ht
  have hq : Continuous q := (Action.chartHomeo (labelled m r)).continuous.comp hs
  have c : IsLocallyConstant (fun y => turns m r (h y)) :=
    ((Action.continuous_arrows (rooted m r) _).mp hg).2.2
  have e (y : Y) : h y • p y = q y := (g y).hom.property
  have link (y : Y) : rotate (turns m r (h y)) (p y).proj = (q y).proj := by
    rw [rotate_turns,e y]
  obtain ⟨t,⟨ht,eq⟩,-⟩ := lift_family hp hq c link
  have et : h = t := funext fun y => lift_unique (p := p y) (eq y).1.symm
    ((e y).trans (eq y).2.symm)
  change IsLocallyConstant h
  rw [et]
  exact ht

def rootRefinement (m r : ℕ) [NeZero r] : Atlas.Refinement (sphereAtlas m r) (rootAtlas m r) where
  proj := rootProjection m r
  onto := projection_onto (m := m) (r := r)
  covering := projection_covering (m := m) (r := r)
  full := inferInstanceAs (projection m r).Full
  faithful := inferInstanceAs (projection m r).Faithful
  continuous_family := root_family

def rootEquivalence (m r : ℕ) [NeZero r] : (sphereAtlas m r).Orb ≌ (rootAtlas m r).Orb :=
  (rootRefinement m r).equivalence

instance root_projection_equivalence : (rootProjection m r).induced.IsEquivalence :=
  (rootRefinement m r).projection_equivalence

def rootPresentation (hm : 2 ≤ m) : (rootAtlas m r).Orb ≌ Point (labelled m r) :=
  (rootEquivalence m r).symm.trans (sphere_presentation hm)

theorem root_object (p : Labelled m r) :
    (rootProjection m r).induced.obj (spherePoint p) = rootPoint p.proj := rfl

def root_arrows (p q : Labelled m r) :
    (spherePoint p ⟶ spherePoint q) ≃ (rootPoint p.proj ⟶ rootPoint q.proj) :=
  (rootRefinement m r).homEquiv (spherePoint p) (spherePoint q)

theorem root_arrows_apply {p q : Labelled m r} (u : spherePoint p ⟶ spherePoint q) :
    root_arrows p q u = (rootProjection m r).induced.map u := rfl

theorem root_arrows_comp {p q s : Labelled m r} (u : spherePoint p ⟶ spherePoint q)
    (v : spherePoint q ⟶ spherePoint s) :
    root_arrows p s (u ≫ v) = root_arrows p q u ≫ root_arrows q s v :=
  (rootProjection m r).induced.map_comp u v

def root_paths (hm : 2 ≤ m) (p q : Labelled m r) :
    (rootPoint p.proj ⟶ rootPoint q.proj) ≃ Twisted m r :=
  (root_arrows p q).symm.trans (sphere_paths hm p q)

theorem root_paths_project (hm : 2 ≤ m) {p q : Labelled m r} (u : spherePoint p ⟶ spherePoint q) :
    root_paths hm p q ((rootProjection m r).induced.map u) = sphere_paths hm p q u :=
  congrArg (sphere_paths hm p q) ((root_arrows p q).symm_apply_apply u)

theorem root_paths_comp (hm : 2 ≤ m) (p q s : Labelled m r)
    (u : rootPoint p.proj ⟶ rootPoint q.proj) (v : rootPoint q.proj ⟶ rootPoint s.proj) :
    root_paths hm p s (u ≫ v) = root_paths hm p q u * root_paths hm q s v := by
  obtain ⟨u,rfl⟩ := (root_arrows p q).surjective u
  obtain ⟨v,rfl⟩ := (root_arrows q s).surjective v
  rw [← root_arrows_comp,root_arrows_apply,root_arrows_apply,root_arrows_apply,
    root_paths_project,root_paths_project,root_paths_project]
  exact Action.label_comp (labelled m r) u v

def root_loops (hm : 2 ≤ m) (p : Labelled m r) :
    (rootPoint p.proj ⟶ rootPoint p.proj) ≃* Twisted m r where
  __ := root_paths hm p p
  map_mul' := root_paths_comp hm p p p

theorem root_loops_project (hm : 2 ≤ m) {p : Labelled m r} (u : spherePoint p ⟶ spherePoint p) :
    root_loops hm p ((rootProjection m r).induced.map u) = sphere_loops hm p u :=
  root_paths_project hm u

theorem root_vertex (hm : 2 ≤ m) (x : Stable m r) :
    Nonempty ((rootPoint x ⟶ rootPoint x) ≃* Twisted m r) := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  exact ⟨root_loops hm p⟩

end LeanK6.Divisibility.Orbifold
end
