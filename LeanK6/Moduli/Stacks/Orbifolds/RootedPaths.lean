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

public import LeanK6.Moduli.Stacks.Orbifolds.Rooted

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

def rootJump {x y : Stable m r} (g : Gauge m r) (h : rotate g y = x) : rootPoint x ⟶ rootPoint y :=
  (rootAtlas m r).jump (show (⟨x⟩ : Action.Chart (rooted m r)) ⟶ ⟨y⟩ from ⟨g,h⟩)

def sphereJump {p q : Labelled m r} (t : Twisted m r) (h : t • q = p) :
    spherePoint p ⟶ spherePoint q :=
  (sphereAtlas m r).jump (show (⟨p⟩ : Action.Chart (labelled m r)) ⟶ ⟨q⟩ from ⟨t,h⟩)

theorem root_jump_project {p q : Labelled m r} (t : Twisted m r) (h : t • q = p) :
    (rootProjection m r).induced.map (sphereJump t h) =
      rootJump (turns m r t) ((rotate_turns t q).trans (congrArg Bundle.TotalSpace.proj h)) :=
  (rootProjection m r).map_jump (show (⟨p⟩ : Action.Chart (labelled m r)) ⟶ ⟨q⟩ from ⟨t,h⟩)

theorem root_jump (hm : 2 ≤ m) {p q : Labelled m r} (t : Twisted m r) (h : t • q = p) :
    root_paths hm p q
      (rootJump (turns m r t) ((rotate_turns t q).trans (congrArg Bundle.TotalSpace.proj h))) = t := by
  rw [← root_jump_project,root_paths_project]
  exact sphere_jump hm t h

theorem root_jump_lift (hm : 2 ≤ m) (p q : Labelled m r) (g : Gauge m r)
    (h : rotate g q.proj = p.proj) :
    turns m r (root_paths hm p q (rootJump g h)) = g ∧
    root_paths hm p q (rootJump g h) • q = p := by
  obtain ⟨t,⟨rfl,ht⟩,-⟩ := lift_arrow q p g h
  rw [root_jump hm t ht]
  exact ⟨rfl,ht⟩

theorem root_inertia (hm : 2 ≤ m) (p : Labelled m r)
    (g : MulAction.stabilizer (Gauge m r) p.proj) :
    root_loops hm p ((rootAtlas m r).inertia (⟨p.proj⟩ : Action.Chart (rooted m r))
      (show (⟨p.proj⟩ : Action.Chart (rooted m r)) ⟶ ⟨p.proj⟩ from
        ⟨g.val,MulAction.mem_stabilizer_iff.mp g.property⟩)) = ((stabilizerEquiv p).symm g).val := by
  obtain ⟨t,rfl⟩ := (stabilizerEquiv p).surjective g
  rw [MulEquiv.symm_apply_apply]
  exact root_jump hm t.val (MulAction.mem_stabilizer_iff.mp t.property)

theorem root_labels (hm : 2 ≤ m) (p q : Labelled m r) (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    turns m r (root_paths hm p q u) = Point.label ((Action.labels (rooted m r)).map u) := by
  obtain ⟨v,rfl⟩ := (root_arrows p q).surjective u
  rw [root_arrows_apply,root_paths_project]
  exact (Action.label_map comparisonMap
    (projection_covering (m := m) (r := r)).continuous v).symm

def rootSegment {x y : Stable m r} (γ : Path.Homotopic.Quotient x y) : rootPoint x ⟶ rootPoint y :=
  (rootAtlas m r).segment (γ.map (Action.chartHomeo (rooted m r)).symm.toContinuousMap)

def sphereSegment {p q : Labelled m r} (γ : Path.Homotopic.Quotient p q) :
    spherePoint p ⟶ spherePoint q :=
  (sphereAtlas m r).segment (γ.map (Action.chartHomeo (labelled m r)).symm.toContinuousMap)

def rootForget (m r : ℕ) [NeZero r] : C(Labelled m r, Stable m r) :=
  ⟨Bundle.TotalSpace.proj,Labelled.isCoveringMap.continuous⟩

theorem root_segment_project {p q : Labelled m r} (γ : Path.Homotopic.Quotient p q) :
    (rootProjection m r).induced.map (sphereSegment γ) = rootSegment (γ.map (rootForget m r)) := by
  unfold sphereSegment rootSegment
  rw [Atlas.Map.map_segment,← Path.Homotopic.Quotient.map_comp,← Path.Homotopic.Quotient.map_comp]
  rfl

theorem root_segment_one (hm : 2 ≤ m) {p q : Labelled m r} (γ : Path.Homotopic.Quotient p q) :
    root_paths hm p q (rootSegment (γ.map (rootForget m r))) = 1 := by
  rw [← root_segment_project,root_paths_project]
  exact Action.label_segment (labelled m r)
    (γ.map (Action.chartHomeo (labelled m r)).symm.toContinuousMap)

theorem root_segment_cast {x y y' : Stable m r} (γ : Path.Homotopic.Quotient x y) (h : y' = y) :
    rootSegment (γ.cast rfl h) ≫ rootJump 1 ((rotate_one y).trans h.symm) = rootSegment γ := by
  subst y'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have e : rootJump 1 (rotate_one y) = 𝟙 (rootPoint y) :=
    (rootAtlas m r).jump_id (⟨y⟩ : Action.Chart (rooted m r))
  rw [e,Category.comp_id]

def rootEndpoint (p : Labelled m r) {y : Stable m r} (γ : Path.Homotopic.Quotient p.proj y) :
    Labelled m r := (Labelled.isCoveringMap.monodromy γ ⟨p,rfl⟩).val

theorem root_endpoint (p : Labelled m r) {y : Stable m r} (γ : Path.Homotopic.Quotient p.proj y) :
    (rootEndpoint p γ).proj = y := (Labelled.isCoveringMap.monodromy γ ⟨p,rfl⟩).property

theorem root_segment (hm : 2 ≤ m) (p q : Labelled m r) (γ : Path.Homotopic.Quotient p.proj q.proj) :
    turns m r (root_paths hm p q (rootSegment γ)) = 1 ∧
      root_paths hm p q (rootSegment γ) • q = rootEndpoint p γ := by
  let s := rootEndpoint p γ
  have hs : s.proj = q.proj := root_endpoint p γ
  let δ : Path.Homotopic.Quotient p s := Labelled.isCoveringMap.liftPathQuotient γ ⟨p,rfl⟩
  have e : δ.map (rootForget m r) = γ.cast rfl hs :=
    Labelled.isCoveringMap.map_liftPathQuotient γ ⟨p,rfl⟩
  have he : rootSegment (δ.map (rootForget m r)) ≫
      rootJump 1 ((rotate_one q.proj).trans hs.symm) = rootSegment γ := by
    rw [e,root_segment_cast]
  rw [← he,root_paths_comp hm p s q,root_segment_one,one_mul]
  exact root_jump_lift hm s q 1 _

end LeanK6.Divisibility.Orbifold
end
