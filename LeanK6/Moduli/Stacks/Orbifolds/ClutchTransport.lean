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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchCanonical
public import LeanK6.Moduli.Stacks.Orbifolds.Directions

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

theorem model_clutch_eq (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Point.family (labelledClutch J r) ⋙ rootModel hn =
      ((rootModel ht).prod (rootModel hs)) ⋙ (rootClutch J r).induced :=
  CategoryTheory.Functor.ext_of_iso (modelClutchIso J r ht hs hn)
    (fun x => congrArg rootPoint (J.glue_proj x.1.lift x.2.lift))
    (fun x => clutch_index_eq J x.1.lift x.2.lift)

theorem model_clutch_horizontal (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) (q : Labelled s r) :
    Point.map ((labelledClutch J r).comp ((labelled t r).left (labelled s r) q)) ⋙ rootModel hn =
      rootModel ht ⋙ (rootClutch J r).horizontal (rootPoint q.proj) := by
  have e := congrArg (fun f => CategoryTheory.Prod.sectL (Point (labelled t r)) (modelPoint q) ⋙ f)
    (model_clutch_eq J r ht hs hn)
  refine e.trans (CategoryTheory.Functor.hext (fun _ => rfl) ?_)
  intro x y u
  apply heq_of_eq
  change (rootClutch J r).induced.map
    ((rootModel ht).map u ×ₘ (rootModel hs).map (𝟙 (modelPoint q))) = _
  rw [CategoryTheory.Functor.map_id,Atlas.Family.map_horizontal]
  rfl

theorem model_clutch_vertical (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) (p : Labelled t r) :
    Point.map ((labelledClutch J r).comp ((labelled t r).right (labelled s r) p)) ⋙ rootModel hn =
      rootModel hs ⋙ (rootClutch J r).vertical (rootPoint p.proj) := by
  have e := congrArg (fun f => CategoryTheory.Prod.sectR (modelPoint p) (Point (labelled s r)) ⋙ f)
    (model_clutch_eq J r ht hs hn)
  refine e.trans (CategoryTheory.Functor.hext (fun _ => rfl) ?_)
  intro x y u
  apply heq_of_eq
  change (rootClutch J r).induced.map
    ((rootModel ht).map (𝟙 (modelPoint p)) ×ₘ (rootModel hs).map u) = _
  rw [CategoryTheory.Functor.map_id,Atlas.Family.map_vertical]
  rfl

theorem clutch_algebraic (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    theory.Alg (theory.prod (A := labelled t r) (B := labelled s r) (stack r ht) (stack r hs))
      (stack r hn) (labelledClutch J r) :=
  glue_hol J ht hs hn

theorem root_horizontal_admissible (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (y : (rootAtlas s r).Orb) :
    (rootCanonical ht).Admissible (rootCanonical hn) ((rootClutch J r).horizontal y) := by
  obtain ⟨q,hq⟩ := labelled_surj (rootValue y)
  have e : rootPoint q.proj = y := congrArg rootPoint hq
  subst y
  refine (rootNormalized ht).descend_map (rootNormalized hn) (model_clutch_horizontal J ht hs hn q) ?_
  exact Point.admissible theory (stack r ht)
    (theory.comp (theory.alg_left (stack r ht) (stack r hs) q) (clutch_algebraic J r ht hs hn))

theorem root_vertical_admissible (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (x : (rootAtlas t r).Orb) :
    (rootCanonical hs).Admissible (rootCanonical hn) ((rootClutch J r).vertical x) := by
  obtain ⟨p,hp⟩ := labelled_surj (rootValue x)
  have e : rootPoint p.proj = x := congrArg rootPoint hp
  subst x
  refine (rootNormalized hs).descend_map (rootNormalized hn) (model_clutch_vertical J ht hs hn p) ?_
  exact Point.admissible theory (stack r hs)
    (theory.comp (theory.alg_right (stack r ht) (stack r hs) p) (clutch_algebraic J r ht hs hn))

variable (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) (E : LocalSystem (rootAtlas n r).Orb)
    (ss : E.Semisimple) (c : E.H)

include ht hs in
theorem root_clutch_lemma_4_1 {x x' : (rootAtlas t r).Orb} {y y' : (rootAtlas s r).Orb}
    (u : x ⟶ x') (v : y ⟶ y') :
    ((rootCanonical hn).lift E ss c).val _ _ (((rootClutch J r).horizontal y').map u) =
      E.parallel (((rootClutch J r).vertical x).map v)
        (((rootCanonical hn).lift E ss c).val _ _ (((rootClutch J r).horizontal y).map u)) :=
  (rootClutch J r).lemma_4_1 E ss c v (root_horizontal_admissible J ht hs hn y)
    (root_horizontal_admissible J ht hs hn y') u

include ht hs in
theorem root_clutch_tangent {y y' : (rootAtlas s r).Orb} (v : y ⟶ y')
    (γ : C(ℝ,(rootAtlas t r).Obj))
    {u : E.fiber (((rootClutch J r).horizontal y).obj ((rootAtlas t r).vertex (γ 0)))}
    {w : E.fiber (((rootClutch J r).horizontal y').obj ((rootAtlas t r).vertex (γ 0)))}
    (hu : HasValue (Atlas.primitive E ((rootCanonical hn).lift E ss c)
      ((rootClutch J r).horizontal y) γ) u)
    (hw : HasValue (Atlas.primitive E ((rootCanonical hn).lift E ss c)
      ((rootClutch J r).horizontal y') γ) w) :
    w = E.parallel (((rootClutch J r).vertical ((rootAtlas t r).vertex (γ 0))).map v) u :=
  (rootClutch J r).tangent_lemma_4_1 E ss c v (root_horizontal_admissible J ht hs hn y)
    (root_horizontal_admissible J ht hs hn y') γ hu hw

end LeanK6.Divisibility.Orbifold
end
