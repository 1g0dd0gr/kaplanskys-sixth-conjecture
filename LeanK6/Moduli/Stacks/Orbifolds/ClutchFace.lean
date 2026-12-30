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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchHalf
public import LeanK6.ColoredSpheres.Cabling.Component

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

theorem boundaryJoin : Join (big e d) (small e d) m (position e d).a :=
  ⟨split_sum e d,split_place e d,small_one e d⟩

def rootFace (r : ℕ) [NeZero r] :
    (rootAtlas (big e d) r).Orb × (rootAtlas (small e d) r).Orb ⥤ (rootAtlas m r).Orb :=
  (rootClutch (boundaryJoin e d) r).induced ⋙ (rootMarking r (position e d).braid).induced

def labelledFace (r : ℕ) [NeZero r] :
    Cover.Map ((labelled (big e d) r).prod (labelled (small e d) r)) (labelled m r) :=
  (labelledMarking r (position e d).braid).comp (labelledClutch (boundaryJoin e d) r)

theorem labelled_face_hom (r : ℕ) [NeZero r] : (labelledFace e d r).hom = faceHom r e d := rfl

theorem labelled_face_alg (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    theory.Alg (theory.prod (A := labelled (big e d) r) (B := labelled (small e d) r)
      (stack r (big_two e d)) (stack r (small_two e d))) (stack r hm) (labelledFace e d r) :=
  theory.comp (clutch_algebraic (boundaryJoin e d) r (big_two e d) (small_two e d) hm)
    (move_hol (position e d).braid hm)

theorem root_face_model (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    Point.map (labelledFace e d r) ⋙ rootModel hm =
      rootProductModel (big_two e d) (small_two e d) ⋙ rootFace e d r := by
  let J := boundaryJoin e d
  let c := (position e d).braid
  change Point.map (labelledClutch J r) ⋙ Point.map (labelledMarking r c) ⋙ rootModel hm = _
  rw [model_marking_eq]
  exact congrArg (fun f => f ⋙ (rootMarking r c).induced)
    (root_product_model_eq J r (big_two e d) (small_two e d) hm)

theorem root_face_admissible (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    (rootProductCanonical (big_two e d) (small_two e d)).Admissible
      (rootCanonical hm) (rootFace e d r) :=
  marked_clutch_admissible (boundaryJoin e d) r (big_two e d) (small_two e d) hm _

def faceLift (p : Labelled (big e d) r) (q : Labelled (small e d) r) : Labelled m r :=
  (position e d).braid • (boundaryJoin e d).glue p q

def rootFacePoint (x : Stable (big e d) r) (y : Stable (small e d) r) : (rootAtlas m r).Orb :=
  (rootFace e d r).obj (rootPoint x,rootPoint y)

theorem root_face_object (x : Stable (big e d) r) (y : Stable (small e d) r) :
    rootFacePoint e d x y = rootPoint ((position e d).braid • (boundaryJoin e d).graft x y) := rfl

def faceIndex (p : Labelled (big e d) r) (q : Labelled (small e d) r) :
    rootPoint (faceLift e d p q).proj ⟶ rootFacePoint e d p.proj q.proj :=
  (rootMarking r (position e d).braid).induced.map (clutchIndex (boundaryJoin e d) p q)

def facePaths (hm : 2 ≤ m) (p p' : Labelled (big e d) r) (q q' : Labelled (small e d) r) :
    (rootFacePoint e d p.proj q.proj ⟶ rootFacePoint e d p'.proj q'.proj) ≃ Twisted m r :=
  (Iso.homCongr (asIso (faceIndex e d p q)).symm (asIso (faceIndex e d p' q')).symm).trans
    (root_paths hm (faceLift e d p q) (faceLift e d p' q'))

theorem root_face_paths (hm : 2 ≤ m) (p p' : Labelled (big e d) r) (q q' : Labelled (small e d) r)
    (u : rootPoint p.proj ⟶ rootPoint p'.proj) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    facePaths e d hm p p' q q' ((rootFace e d r).map (u ×ₘ v)) =
      faceHom r e d (root_paths (big_two e d) p p' u,root_paths (small_two e d) q q' v) := by
  have h := marked_clutch_paths (boundaryJoin e d) (big_two e d) (small_two e d) hm
    (position e d).braid p p' q q' u v
  rw [clutchPath,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_inv] at h
  exact h

def faceLoops (hm : 2 ≤ m) (p : Labelled (big e d) r) (q : Labelled (small e d) r) :
    (rootFacePoint e d p.proj q.proj ⟶ rootFacePoint e d p.proj q.proj) ≃* Twisted m r where
  __ := facePaths e d hm p p q q
  map_mul' u v := by
    let f := faceIndex e d p q
    let z := faceLift e d p q
    change root_paths hm z z (f ≫ (u ≫ v) ≫ inv f) =
      root_paths hm z z (f ≫ u ≫ inv f) * root_paths hm z z (f ≫ v ≫ inv f)
    rw [← root_paths_comp]
    simp only [Category.assoc,IsIso.inv_hom_id_assoc]

theorem root_face_group (hm : 2 ≤ m) (p : Labelled (big e d) r) (q : Labelled (small e d) r) :
    ((rootFace e d r).mapVertexGroup (rootPoint p.proj,rootPoint q.proj)).comp
      (rootPair (big_two e d) (small_two e d) p q) =
    (faceLoops e d hm p q).symm.toMonoidHom.comp (faceHom r e d) := by
  apply MonoidHom.ext
  rintro ⟨g,h⟩
  apply (faceLoops e d hm p q).injective
  change facePaths e d hm p p q q ((rootFace e d r).map
    ((root_paths (big_two e d) p p).symm g ×ₘ (root_paths (small_two e d) q q).symm h)) =
      faceLoops e d hm p q ((faceLoops e d hm p q).symm _)
  rw [root_face_paths,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

theorem root_face_balance (hm : 2 ≤ m) (p : Labelled (big e d) r) (q : Labelled (small e d) r)
    (z : Four.Root r) :
    (rootFace e d r).map (rootPair (big_two e d) (small_two e d) p q ((faceNode r e d).a z,1)) =
    (rootFace e d r).map (rootPair (big_two e d) (small_two e d) p q (1,(faceNode r e d).b z)) := by
  let f := ((rootFace e d r).mapVertexGroup (rootPoint p.proj,rootPoint q.proj)).comp
    (rootPair (big_two e d) (small_two e d) p q)
  change f ((faceNode r e d).a z,1) = f (1,(faceNode r e d).b z)
  unfold f
  rw [root_face_group e d hm]
  exact congrArg (faceLoops e d hm p q).symm (face_balance r e d z)

end LeanK6.Divisibility.Orbifold
end
