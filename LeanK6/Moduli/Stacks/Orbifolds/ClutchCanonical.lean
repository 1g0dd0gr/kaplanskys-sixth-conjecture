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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchModel
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchRepresentative
public import LeanK6.Moduli.Stacks.Orbifolds.Canonical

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

def rootValue (x : (rootAtlas m r).Orb) : Stable m r := ((rootAtlas m r).point x).val

def rootResolution (hm : 2 ≤ m) : Resolution (Point (labelled m r)) (rootAtlas m r).Orb where
  proj := rootModel hm
  onto x := by
    obtain ⟨p,h⟩ := labelled_surj (rootValue x)
    exact ⟨modelPoint p,congrArg rootPoint h⟩

theorem root_model_jump (hm : 2 ≤ m) {p q : Labelled m r} (g : Twisted m r) (h : g • q = p) :
    (rootModel hm).map (modelEdge p q g) =
      rootJump (turns m r g) ((rotate_turns g q).trans (congrArg Bundle.TotalSpace.proj h)) :=
  (root_paths hm p q).injective ((root_model_map hm p q g).trans (root_jump hm g h).symm)

theorem root_model_finish (hm : 2 ≤ m) {x y : Point (labelled m r)} (p : x ⟶ y)
    (e : (rootModel hm).obj x = (rootModel hm).obj y)
    (hp : (rootModel hm).map p = eqToHom e) : Point.finish p = x.lift := by
  let u : Labelled m r := x.lift
  let v : Labelled m r := y.lift
  have h : u.proj = v.proj := congrArg rootValue e
  have eq : (rootModel hm).map (modelEdge u v p) = rootJump 1 ((rotate_one v.proj).trans h.symm) :=
    hp.trans (root_jump_eq h).symm
  have k := (root_jump_lift hm u v 1 ((rotate_one v.proj).trans h.symm)).2
  rw [← eq,root_model_map] at k
  exact k

theorem Point.integral_zero {A : Cover} (h : Theory) (s : h.Str A) (E : LocalSystem (Point A))
    (ss : E.Semisimple) (c : E.H) {x y : Point A} (p : x ⟶ y) (hp : Point.finish p = x.lift) :
    ((Point.canonical h s).lift E ss c).val _ _ p = 0 := by
  change Point.integral h s E c p = 0
  rw [Point.integral,hp,← h.form_sub s _ (Point.split E ss x) _ x.lift x.lift x.lift,sub_self]

def labelCanonical (hm : 2 ≤ m) : Representatives (Point (labelled m r)) :=
  Point.canonical theory (stack r hm)

def rootNormalized (hm : 2 ≤ m) : Resolution.Normalized (rootResolution (r := r) hm) where
  rep := labelCanonical hm
  zero E ss c x :=
    Point.integral_zero theory (stack r hm) _ ((rootResolution hm).pull_semisimple E ss)
      (E.pullH (rootModel hm) c) ((rootResolution hm).liftIdentity x)
      (root_model_finish hm _ _ ((rootResolution hm).proj_identity x))

def rootCanonical (hm : 2 ≤ m) : Representatives (rootAtlas m r).Orb :=
  (rootNormalized hm).downstairs

theorem root_model_admissible (hm : 2 ≤ m) :
    (labelCanonical (r := r) hm).Admissible (rootCanonical hm) (rootModel hm) :=
  (rootNormalized hm).admissible

theorem root_integral (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple)
    (c : E.H) (p q : Labelled m r) (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    ((rootCanonical hm).lift E ss c).val _ _ u =
      Point.integral theory (stack r hm) (E.pull (rootModel hm)) (E.pullH (rootModel hm) c)
        (modelEdge p q (root_paths hm p q u)) := by
  have h := (root_model_admissible hm).pull E ss c
  have e := congrArg (fun z => z.val _ _ (modelEdge p q (root_paths hm p q u))) h.symm
  exact (congrArg (((rootCanonical hm).lift E ss c).val _ _) (root_model_inv hm p q u)).symm.trans e

theorem root_integral_jump (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple)
    (c : E.H) {x y : Stable m r} (g : Gauge m r) (h : rotate g y = x) :
    ((rootCanonical hm).lift E ss c).val _ _ (rootJump g h) = 0 := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  rw [root_integral hm E ss c p q]
  exact Point.integral_zero theory (stack r hm) (E.pull (rootModel hm))
    (root_model_semisimple hm E ss) _ _ (root_jump_lift hm p q g h).2

end LeanK6.Divisibility.Orbifold
end
