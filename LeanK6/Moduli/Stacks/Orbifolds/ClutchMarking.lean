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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchProduct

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
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

variable {m r t s n a : ℕ} [NeZero r] (J : Join t s n a)

open LeanK6.PeriodMaps.Sphere.Geo

def markingGauge (r : ℕ) (c : Disk m) : Gauge m r →* Gauge m r where
  toFun g := ⟨fun i j => g.val ((positions m c).symm i) ((positions m c).symm j),
    fun _ _ => g.property _ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem marking_turns (c : Disk m) (g : Twisted m r) :
    markingGauge r c (turns m r g) = turns m r (conjDisk r c g) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [conjDisk_mk]
  refine gauge_ext fun i j => ?_
  change turn r ^ exponent x ((positions m c).symm i) ((positions m c).symm j) =
    turn r ^ exponent (conjMotion c x) i j
  refine congrArg (fun k : ℤ => turn r ^ k) ?_
  simp only [exponent,(positions m c).symm.injective.eq_iff]
  split
  · rfl
  · change _ = total (wind m ⟨c * x.1.val * c⁻¹,orderedNormal.conj_mem _ x.1.property c⟩).toAdd i j
    rw [wind_conj,windings_right]
    rfl

theorem marking_action (c : Disk m) (g : Gauge m r) (x : Stable m r) :
    c • rotate g x = rotate (markingGauge r c g) (c • x) := by
  obtain ⟨g,rfl⟩ := turns_onto g
  obtain ⟨p,rfl⟩ := labelled_surj x
  rw [marking_turns,rotate_turns,← Labelled.smul_proj,← Labelled.smul_proj,
    Labelled.move_smul,rotate_turns]

def labelledMarking (r : ℕ) [NeZero r] (c : Disk m) : Cover.Map (labelled m r) (labelled m r) where
  hom := conjDisk r c
  map p := c • (show Labelled m r from p)
  equiv := Labelled.move_smul c

def rootedMarking (r : ℕ) [NeZero r] (c : Disk m) : Cover.Map (rooted m r) (rooted m r) where
  hom := markingGauge r c
  map x := c • (show Stable m r from x)
  equiv := marking_action c

def sphereMarking (r : ℕ) [NeZero r] (c : Disk m) : Atlas.Map (sphereAtlas m r) (sphereAtlas m r) :=
  Action.continuousMap (A := labelled m r) (B := labelled m r) (labelledMarking r c)
    ((Action.chartHomeo (labelled m r)).symm.continuous.comp
      ((continuous_const_smul c : Continuous (fun p : Labelled m r => c • p)).comp
        (Action.chartHomeo (labelled m r)).continuous))

def rootMarking (r : ℕ) [NeZero r] (c : Disk m) : Atlas.Map (rootAtlas m r) (rootAtlas m r) :=
  Action.continuousMap (rootedMarking r c)
    ((Action.chartHomeo (rooted m r)).symm.continuous.comp
      ((continuous_const_smul c : Continuous (fun x : Stable m r => c • x)).comp
        (Action.chartHomeo (rooted m r)).continuous))

theorem sphere_marking_paths (hm : 2 ≤ m) (c : Disk m) {p q : Labelled m r}
    (u : spherePoint p ⟶ spherePoint q) :
    sphere_paths hm (c • p) (c • q) ((sphereMarking r c).induced.map u) =
      conjDisk r c (sphere_paths hm p q u) :=
  Action.label_map (labelledMarking r c) (sphereMarking r c).objects u

theorem marking_projects (c : Disk m) {x y : (sphereAtlas m r).Orb} (u : x ⟶ y) :
    (rootProjection m r).induced.map ((sphereMarking r c).induced.map u) =
      (rootMarking r c).induced.map ((rootProjection m r).induced.map u) := by
  have k := Atlas.Map.square (sphereMarking r c) (rootProjection m r)
    (rootProjection m r) (rootMarking r c)
    (fun x => 𝟙 ((rootProjection m r).base.obj ((sphereMarking r c).base.obj x)))
    ((rootAtlas m r).unit.comp ((rootProjection m r).objects.comp (sphereMarking r c).objects))
    (fun g => Subtype.ext ((mul_one _).trans ((marking_turns c g.val).symm.trans (one_mul _).symm))) u
  erw [Atlas.jump_id,Atlas.jump_id,Category.comp_id,Category.id_comp] at k
  exact k

theorem root_marking_paths (hm : 2 ≤ m) (c : Disk m) (p q : Labelled m r)
    (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    root_paths hm (c • p) (c • q) ((rootMarking r c).induced.map u) =
      conjDisk r c (root_paths hm p q u) := by
  obtain ⟨u,rfl⟩ := (root_arrows p q).surjective u
  rw [root_arrows_apply,← marking_projects,root_paths_project,root_paths_project,
    sphere_marking_paths]

theorem root_marking_jumps (c : Disk m) {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) :
    (rootMarking r c).induced.map (rootJump g e) =
      rootJump (markingGauge r c g) ((marking_action c g y).symm.trans (congrArg (c • ·) e)) :=
  (rootMarking r c).map_jump (show (⟨x⟩ : Action.Chart (rooted m r)) ⟶ ⟨y⟩ from ⟨g,e⟩)

theorem model_marking_eq (r : ℕ) [NeZero r] (hm : 2 ≤ m) (c : Disk m) :
    Point.map (labelledMarking r c) ⋙ rootModel hm = rootModel hm ⋙ (rootMarking r c).induced := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y g
  apply heq_of_eq
  let p : Labelled m r := x.lift
  let q : Labelled m r := y.lift
  change (rootModel hm).map (modelEdge (c • p) (c • q) (conjDisk r c g)) =
    (rootMarking r c).induced.map ((rootModel hm).map (modelEdge p q g))
  apply (root_paths hm (c • p) (c • q)).injective
  rw [root_model_map,root_marking_paths hm c p q,root_model_map]

theorem root_marking_admissible (r : ℕ) [NeZero r] (hm : 2 ≤ m) (c : Disk m) :
    (rootCanonical hm).Admissible (rootCanonical hm) (rootMarking r c).induced :=
  (rootNormalized hm).descend_map (rootNormalized hm) (model_marking_eq r hm c)
    (Point.admissible theory (stack r hm) (move_hol c hm))

theorem marked_clutch_paths (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (c : Disk n) (p p' : Labelled t r) (q q' : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p'.proj) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    root_paths hn (c • J.glue p q) (c • J.glue p' q')
      ((rootMarking r c).induced.map (clutchPath J p p' q q' u v)) =
      conjDisk r c (clutchHom r J.sum J.mark J.one
        (root_paths ht p p' u,root_paths hs q q' v)) := by
  rw [root_marking_paths hn c (J.glue p q) (J.glue p' q'),root_clutch_paths J ht hs]

theorem marked_clutch_admissible (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s)
    (hn : 2 ≤ n) (c : Disk n) :
    (rootProductCanonical ht hs).Admissible (rootCanonical hn)
      ((rootClutch J r).induced ⋙ (rootMarking r c).induced) :=
  (root_clutch_admissible J r ht hs hn).comp (root_marking_admissible r hn c)

end LeanK6.Divisibility.Orbifold
end
