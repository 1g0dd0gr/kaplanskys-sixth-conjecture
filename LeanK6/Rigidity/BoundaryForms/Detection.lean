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
open scoped CategoryTheory.Prod

namespace Slice

variable {m n l r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {hl : 2 ≤ l}
    {f : Twisted m r →* Twisted n r} {g : Twisted n r →* Twisted l r} (F : Slice hm hn f)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted n r →* Module.End ℂ V) (a : H1 ρ)

theorem restriction_iff :
    (system hn ρ).pullH F.base (descend hn ρ a) = 0 ↔ Cochain.restrict ρ f a = 0 := by
  let P := F.identify ρ (ρ.comp f) LinearMap.id (fun _ _ => rfl)
  have eq : P.pushH ((system hn ρ).pullH F.base (descend hn ρ a)) =
      descend hm (ρ.comp f) (Cochain.restrict ρ f a) := by
    refine (F.identify_class ρ (ρ.comp f) LinearMap.id (fun _ _ => rfl) a).trans ?_
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  have inj : Function.Injective P.pushH := Chart.class_injective P
    (F.bijective ρ (ρ.comp f) _ (fun _ _ => rfl) Function.bijective_id)
  rw [← descend_zero hm (ρ.comp f),← eq, map_eq_zero_iff _ inj]

theorem image_zero (ss : Semisimple ρ) (h : Cochain.restrict ρ f a = 0) {x y : (rootAtlas m r).Orb}
    (b : x ⟶ y) : (periods hn ρ ss a).val _ _ (F.base.map b) = 0 :=
  congrArg (fun z => z.val x y b) (Representatives.vanishes F.admissible (system hn ρ)
    (semisimple hn ρ ss) (descend hn ρ a) ((F.restriction_iff ρ a).mpr h))

end Slice

theorem axes_zero {A D B : Type} [Groupoid.{0} A] [Groupoid.{0} D] [Groupoid.{0} B]
    (F : A × D ⥤ B) (E : LocalSystem B) (z : E.Z)
    (left : ∀ (d : D) (x y : A) (b : x ⟶ y), z.val _ _ (F.map (b ×ₘ 𝟙 d)) = 0)
    (right : ∀ (x : A) (d d' : D) (b : d ⟶ d'), z.val _ _ (F.map (𝟙 x ×ₘ b)) = 0) :
    E.pullH F (E.classOf z) = 0 := by
  have hz : E.pullZ F z = 0 := by
    refine Subtype.ext (funext fun x => funext fun y => funext fun b => ?_)
    change z.val _ _ (F.map b) = 0
    have h : b = (b.1 ×ₘ 𝟙 x.2) ≫ (𝟙 y.1 ×ₘ b.2) :=
      Prod.ext (Category.comp_id b.1).symm (Category.id_comp b.2).symm
    rw [h,F.map_comp,z.property,left,right,map_zero,add_zero]
  exact (congrArg (E.pull F).classOf hz).trans (map_zero _)

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted m r →* Module.End ℂ V) (a : H1 ρ)

def faceLeft (q : Labelled (small e d) r) : Slice (big_two e d) hm
    ((faceHom r e d).comp (MonoidHom.inl _ _)) :=
  (Slice.outside (boundaryJoin e d) (big_two e d) (small_two e d) hm q).comp
    (Slice.marking r hm (position e d).braid)

def faceRight (p : Labelled (big e d) r) : Slice (small_two e d) hm
    ((faceHom r e d).comp (MonoidHom.inr _ _)) :=
  (Slice.inside (boundaryJoin e d) (big_two e d) (small_two e d) hm p).comp
    (Slice.marking r hm (position e d).braid)

theorem face_left_map (q : Labelled (small e d) r)
    {x y : (rootAtlas (big e d) r).Orb} (b : x ⟶ y) :
    (rootFace e d r).map (b ×ₘ 𝟙 (rootPoint q.proj)) = (faceLeft e d hm q).base.map b := by
  unfold rootFace
  rw [CategoryTheory.Functor.comp_map,Atlas.Family.map_horizontal]
  rfl

theorem face_right_map (p : Labelled (big e d) r)
    {x y : (rootAtlas (small e d) r).Orb} (b : x ⟶ y) :
    (rootFace e d r).map (𝟙 (rootPoint p.proj) ×ₘ b) = (faceRight e d hm p).base.map b := by
  unfold rootFace
  rw [CategoryTheory.Functor.comp_map,Atlas.Family.map_vertical]
  rfl

theorem face_zero (ss : Semisimple ρ)
    (ha : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inl _ _)) a = 0)
    (hb : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inr _ _)) a = 0) :
    (system hm ρ).pullH (rootFace e d r) (descend hm ρ a) = 0 := by
  rw [← periods_class hm ρ ss]
  apply axes_zero
  · intro z x y b
    obtain ⟨q,hq⟩ := labelled_surj (rootValue z)
    have ez : rootPoint q.proj = z := congrArg rootPoint hq
    subst z
    exact (congrArg ((periods hm ρ ss a).val _ _) (face_left_map e d hm q b)).trans
      ((faceLeft e d hm q).image_zero ρ a ss ha b)
  · intro z x y b
    obtain ⟨p,hp⟩ := labelled_surj (rootValue z)
    have ez : rootPoint p.proj = z := congrArg rootPoint hp
    subst z
    exact (congrArg ((periods hm ρ ss a).val _ _) (face_right_map e d hm p b)).trans
      ((faceRight e d hm p).image_zero ρ a ss hb b)


end LeanK6.Divisibility.RootForms
end
