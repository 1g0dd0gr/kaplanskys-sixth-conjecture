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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchFace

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

open Harmonic Spheres Moduli Canonical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped CategoryTheory.Prod

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n)

def Point.mapIsoOfHom {A B : Cover} (f g : Cover.Map A B) (h : f.hom = g.hom) :
    Point.map f ≅ Point.map g :=
  NatIso.ofComponents (fun x => asIso (Point.edge _ _ 1)) (by
    intro x y p
    change f.hom (Point.label p) * 1 = 1 * g.hom (Point.label p)
    rw [mul_one,one_mul,h])

def chosenFace (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    Cover.Map ((labelled (big e d) r).prod (labelled (small e d) r)) (labelled m r) :=
  faceMap (spheres r) e d hm

theorem chosen_face_alg (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    theory.Alg (theory.prod (A := labelled (big e d) r) (B := labelled (small e d) r)
      (stack r (big_two e d)) (stack r (small_two e d))) (stack r hm) (chosenFace e d r hm) :=
  face_alg (spheres r) e d hm

theorem chosen_face_straight (r : ℕ) [NeZero r] (hm : 2 ≤ m) (hc : (position e d).braid = 1) :
    (chosenFace e d r hm).map = (labelledFace e d r).map := by
  funext x
  have h := face_glue (spheres r) e d hm hc x.1 x.2
  change _ = glued r (split_sum e d) (split_place e d) x.1 x.2 at h
  rw [glued_eq r _ _ (small_one e d)] at h
  change (faceMap (spheres r) e d hm).map (x.1,x.2) =
    (position e d).braid • (boundaryJoin e d).glue x.1 x.2
  rw [hc,one_smul]
  exact h

def faceComparison (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    Point.map (chosenFace e d r hm) ⋙ rootModel hm ≅
      rootProductModel (big_two e d) (small_two e d) ⋙ rootFace e d r :=
  let i := Point.mapIsoOfHom (chosenFace e d r hm) (labelledFace e d r) rfl
  (NatIso.ofComponents (G := Point.map (labelledFace e d r) ⋙ rootModel hm)
      (fun x => (rootModel hm).mapIso (i.app x)) (by
    intro x y u
    rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.mapIso_hom,CategoryTheory.Functor.mapIso_hom,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    exact congrArg (rootModel hm).map (i.hom.naturality u))) ≪≫
    eqToIso (root_face_model e d r hm)

theorem root_face_canonical (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb)
    (ss : E.Semisimple) (c : E.H)
    {x y : Point ((labelled (big e d) r).prod (labelled (small e d) r))} (u : x ⟶ y) :
    ((rootCanonical hm).lift E ss c).val _ _
      ((rootFace e d r).map ((rootProductModel (big_two e d) (small_two e d)).map u)) =
    E.parallel ((faceComparison e d r hm).hom.app x)
      (((rootCanonical hm).lift E ss c).val _ _
        ((rootModel hm).map ((Point.map (chosenFace e d r hm)).map u))) :=
  Representatives.along
    ((Point.admissible theory _ (chosen_face_alg e d r hm)).comp (root_model_admissible hm))
    ((rootProductNormalized (big_two e d) (small_two e d)).admissible.comp
      (root_face_admissible e d r hm)) E ss c (faceComparison e d r hm).hom u

theorem Resolution.pullH_zero {A B C : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} C]
    (R : Resolution A B) (F : B ⥤ C) (E : LocalSystem C) (c : E.H) :
    E.pullH (R.proj ⋙ F) c = 0 ↔ E.pullH F c = 0 := by
  have h : E.pullH (R.proj ⋙ F) c = (E.pull F).pullH R.proj (E.pullH F c) := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    rfl
  rw [h,← map_zero ((E.pull F).pullH R.proj),(R.injectiveH (E.pull F)).eq_iff]

theorem root_face_H1 (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb) (c : E.H) :
    (E.forward (faceComparison e d r hm).hom).pushH
      (E.pullH (Point.map (chosenFace e d r hm) ⋙ rootModel hm) c) =
      E.pullH (rootProductModel (big_two e d) (small_two e d) ⋙ rootFace e d r) c :=
  E.prism_class (faceComparison e d r hm).hom c

theorem root_face_zero (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb) (c : E.H) :
    E.pullH (rootFace e d r) c = 0 ↔
      (E.pull (rootModel hm)).pullH (Point.map (chosenFace e d r hm)) (E.pullH (rootModel hm) c) = 0 := by
  have h := (rootProductResolution (big_two e d) (small_two e d)).pullH_zero (rootFace e d r) E c
  change E.pullH (rootProductModel (big_two e d) (small_two e d) ⋙ rootFace e d r) c = 0 ↔ _ at h
  have k : (E.pull (rootModel hm)).pullH (Point.map (chosenFace e d r hm)) (E.pullH (rootModel hm) c) =
      E.pullH (Point.map (chosenFace e d r hm) ⋙ rootModel hm) c := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    rfl
  rw [← h,k]
  constructor
  · intro hc
    rw [← E.prism_class (faceComparison e d r hm).inv c,hc,map_zero]
  · intro hc
    rw [← root_face_H1 e d hm E c,hc,map_zero]

end LeanK6.Divisibility.Orbifold
end
