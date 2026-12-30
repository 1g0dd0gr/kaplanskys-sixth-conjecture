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

public import LeanK6.Rigidity.BoundaryForms.Band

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

inductive Built (r : ℕ) [NeZero r] :
    ∀ {m n : ℕ} {D : Type} [Groupoid.{0} D], 2 ≤ m →
      ((rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb) → Prop
  | identity {m : ℕ} {D : Type} [Groupoid.{0} D] (hm : 2 ≤ m) :
      Built r (n:=m) (D:=D) hm (CategoryTheory.Prod.fst _ _)
  | outer {m n s t a : ℕ} {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m} {hn : 2 ≤ n}
      {f : Twisted m r →* Twisted n r} {U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb}
      (prev : Built r hm U) (lifts : ∀ d, ∃ F : Slice hm hn f, F.base = atPoint U d)
      (J : Join n s t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
      Built r hm (U.prod' (CategoryTheory.Prod.snd _ _ ⋙ P) ⋙ (rootClutch J r).induced)
  | inner {m n s t a : ℕ} {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m} {hn : 2 ≤ n}
      {f : Twisted m r →* Twisted n r} {U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb}
      (prev : Built r hm U) (lifts : ∀ d, ∃ F : Slice hm hn f, F.base = atPoint U d)
      (J : Join s n t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
      Built r hm ((CategoryTheory.Prod.snd _ _ ⋙ P).prod' U ⋙ (rootClutch J r).induced)
  | clutch {t s n a : ℕ} (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
      Built r ht (rootClutch J r).induced
  | reverse {t s n a : ℕ} (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
      Built r hs ((CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
        (rootClutch J r).induced)
  | mark {m n : ℕ} {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m}
      {U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb}
      (prev : Built r hm U) (hn : 2 ≤ n) (c : Disk n) :
      Built r hm (U ⋙ (rootMarking r c).induced)

structure Gluing (D : Type) [Groupoid.{0} D] {m n r : ℕ} [NeZero r]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (f : Twisted m r →* Twisted n r) where
  total : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb
  built : Built r hm total
  lifts : ∀ d : D, {F : Slice hm hn f // F.base = atPoint total d}

namespace Gluing

variable {D : Type} [Groupoid.{0} D] {m n t s a r : ℕ} [NeZero r]
    {hm : 2 ≤ m} {hn : 2 ≤ n} {f : Twisted m r →* Twisted n r} (U : Gluing D hm hn f)

def representative (z : (rootAtlas m r).Orb) : Labelled m r :=
  Spheres.lifted (rootValue z)

theorem projects (z : (rootAtlas m r).Orb) : rootPoint (representative z).proj = z :=
  congrArg rootPoint (Spheres.lifted_proj (rootValue z))

theorem realizes (d : D) : ∃ F : Slice hm hn f, F.base = atPoint U.total d :=
  ⟨(U.lifts d).val,(U.lifts d).property⟩

def slice (d : D) : Slice hm hn f where
  base := atPoint U.total d
  lift := (U.lifts d).val.lift
  act := (U.lifts d).val.act
  hol := (U.lifts d).val.hol
  square := (U.lifts d).val.square.trans
    (congrArg (fun F => rootModel hm ⋙ F) (U.lifts d).property)

def change {g : Twisted m r →* Twisted n r} (e : f = g) : Gluing D hm hn g where
  total := U.total
  built := U.built
  lifts d := by subst g; exact U.lifts d

def identity (D : Type) [Groupoid.{0} D] (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    Gluing D hm hm (MonoidHom.id (Twisted m r)) where
  total := CategoryTheory.Prod.fst _ _
  built := .identity hm
  lifts _ := ⟨Slice.identity r hm,rfl⟩

def outer (J : Join n s t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
    Gluing D hm ht ((outerHom r J.sum J.mark J.one).comp f) :=
  let W : Gluing D hm ht
      (((clutchHom r J.sum J.mark J.one).comp (MonoidHom.inl _ _)).comp f) := {
    total := U.total.prod' (CategoryTheory.Prod.snd _ _ ⋙ P) ⋙ (rootClutch J r).induced
    built := .outer U.built U.realizes J hs ht P
    lifts := fun d => by
      let q := representative (P.obj d)
      have e : rootPoint q.proj = P.obj d := projects (P.obj d)
      refine ⟨(U.slice d).comp (Slice.outside J hn hs ht q),?_⟩
      change (atPoint U.total d) ⋙ (rootClutch J r).horizontal (rootPoint q.proj) = _
      rw [e]
      refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
      intro x y b
      apply heq_of_eq
      change ((rootClutch J r).horizontal (P.obj d)).map (U.total.map (b ×ₘ 𝟙 d)) =
        (rootClutch J r).induced.map (U.total.map (b ×ₘ 𝟙 d) ×ₘ P.map (𝟙 d))
      rw [P.map_id,Atlas.Family.map_horizontal] }
  W.change (congrArg (fun g => g.comp f) (clutch_inl J.sum J.mark J.one))

def inner (J : Join s n t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
    Gluing D hm ht ((innerHom r J.sum J.mark).comp f) :=
  let W : Gluing D hm ht
      (((clutchHom r J.sum J.mark J.one).comp (MonoidHom.inr _ _)).comp f) := {
    total := (CategoryTheory.Prod.snd _ _ ⋙ P).prod' U.total ⋙ (rootClutch J r).induced
    built := .inner U.built U.realizes J hs ht P
    lifts := fun d => by
      let p := representative (P.obj d)
      have e : rootPoint p.proj = P.obj d := projects (P.obj d)
      refine ⟨(U.slice d).comp (Slice.inside J hs hn ht p),?_⟩
      change (atPoint U.total d) ⋙ (rootClutch J r).vertical (rootPoint p.proj) = _
      rw [e]
      refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
      intro x y b
      apply heq_of_eq
      change ((rootClutch J r).vertical (P.obj d)).map (U.total.map (b ×ₘ 𝟙 d)) =
        (rootClutch J r).induced.map (P.map (𝟙 d) ×ₘ U.total.map (b ×ₘ 𝟙 d))
      rw [P.map_id,Atlas.Family.map_vertical] }
  W.change (congrArg (fun g => g.comp f) (clutch_inr J.sum J.mark J.one))

end Gluing


end LeanK6.Divisibility.RootForms
end
