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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchGauge
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchSquare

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

def clutchSquare (r : ℕ) [NeZero r] :
    Atlas.FamilySquare (sphereClutch J r) (rootClutch J r)
      (rootProjection t r) (rootProjection s r) (rootProjection n r) where
  app x d := ⟨1,(rotate_one _).trans (J.glue_proj x.val d.val).symm⟩
  continuous := by
    refine (Action.continuous_arrows (rooted n r) _).mpr ⟨?_,?_,IsLocallyConstant.const 1⟩
    · exact (rootProjection n r).objects.comp (sphereClutch J r).objects
    · exact (rootClutch J r).objects.comp (((rootProjection t r).objects.comp continuous_fst).prodMk
        ((rootProjection s r).objects.comp continuous_snd))
  naturality := by
    intro x y d e g h
    exact Subtype.ext ((mul_one _).trans
      ((gauge_clutch_turns J g.val h.val).symm.trans (one_mul _).symm))

def clutchIso (r : ℕ) [NeZero r] :
    (sphereClutch J r).induced ⋙ (rootProjection n r).induced ≅
    ((rootProjection t r).induced.prod (rootProjection s r).induced) ⋙ (rootClutch J r).induced :=
  (clutchSquare J r).iso

def clutchIndex (p : Labelled t r) (q : Labelled s r) :
    rootPoint (J.glue p q).proj ⟶ rootPoint (J.graft p.proj q.proj) :=
  (clutchSquare J r).component (spherePoint p) (spherePoint q)

theorem clutch_index (p : Labelled t r) (q : Labelled s r) :
    clutchIndex J p q = rootJump 1 ((rotate_one _).trans (J.glue_proj p q).symm) := rfl

theorem root_jump_eq {x y : Stable m r} (e : x = y) :
    rootJump 1 ((rotate_one y).trans e.symm) = eqToHom (congrArg rootPoint e) := by
  subst x
  exact (rootAtlas m r).jump_id (⟨y⟩ : Action.Chart (rooted m r))

theorem clutch_index_eq (p : Labelled t r) (q : Labelled s r) :
    clutchIndex J p q = eqToHom (congrArg rootPoint (J.glue_proj p q)) := root_jump_eq (J.glue_proj p q)

theorem clutch_projects {p p' : Labelled t r} {q q' : Labelled s r}
    (u : spherePoint p ⟶ spherePoint p') (v : spherePoint q ⟶ spherePoint q') :
    (rootProjection n r).induced.map ((sphereClutch J r).induced.map (u ×ₘ v)) ≫
      clutchIndex J p' q' = clutchIndex J p q ≫
      (rootClutch J r).induced.map (root_arrows p p' u ×ₘ root_arrows q q' v) :=
  (clutchSquare J r).product u v

theorem clutch_projects_horizontal {p p' : Labelled t r} (q : Labelled s r)
    (u : spherePoint p ⟶ spherePoint p') :
    (rootProjection n r).induced.map (((sphereClutch J r).horizontal (spherePoint q)).map u) ≫
      clutchIndex J p' q = clutchIndex J p q ≫
      ((rootClutch J r).horizontal (rootPoint q.proj)).map (root_arrows p p' u) :=
  (clutchSquare J r).horizontal (spherePoint q) u

theorem clutch_projects_vertical (p : Labelled t r) {q q' : Labelled s r}
    (v : spherePoint q ⟶ spherePoint q') :
    (rootProjection n r).induced.map (((sphereClutch J r).vertical (spherePoint p)).map v) ≫
      clutchIndex J p q' = clutchIndex J p q ≫
      ((rootClutch J r).vertical (rootPoint p.proj)).map (root_arrows q q' v) :=
  (clutchSquare J r).vertical (spherePoint p) v

def clutchPath (p p' : Labelled t r) (q q' : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p'.proj) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    rootPoint (J.glue p q).proj ⟶ rootPoint (J.glue p' q').proj :=
  clutchIndex J p q ≫ (rootClutch J r).induced.map (u ×ₘ v) ≫ inv (clutchIndex J p' q')

theorem clutch_path_project {p p' : Labelled t r} {q q' : Labelled s r}
    (u : spherePoint p ⟶ spherePoint p') (v : spherePoint q ⟶ spherePoint q') :
    clutchPath J p p' q q' (root_arrows p p' u) (root_arrows q q' v) =
      (rootProjection n r).induced.map ((sphereClutch J r).induced.map (u ×ₘ v)) := by
  rw [clutchPath,← Category.assoc,← clutch_projects J u v,Category.assoc,IsIso.hom_inv_id]
  exact Category.comp_id _

theorem root_clutch_paths (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q q' : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p'.proj) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    root_paths hn (J.glue p q) (J.glue p' q') (clutchPath J p p' q q' u v) =
      clutchHom r J.sum J.mark J.one (root_paths ht p p' u,root_paths hs q q' v) := by
  obtain ⟨u,rfl⟩ := (root_arrows p p').surjective u
  obtain ⟨v,rfl⟩ := (root_arrows q q').surjective v
  rw [clutch_path_project,root_arrows_apply,root_arrows_apply,
    root_paths_project,root_paths_project,root_paths_project]
  exact sphere_clutch_paths J ht hs hn u v

theorem root_clutch_loops (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p.proj) (v : rootPoint q.proj ⟶ rootPoint q.proj) :
    root_loops hn (J.glue p q) (clutchPath J p p q q u v) =
      clutchHom r J.sum J.mark J.one (root_loops ht p u,root_loops hs q v) :=
  root_clutch_paths J ht hs hn p p q q u v

end LeanK6.Divisibility.Orbifold
end
