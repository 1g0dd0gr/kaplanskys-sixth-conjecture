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

public import LeanK6.Rigidity.BoundaryForms.Boundary
public import LeanK6.Moduli.MarkedSpheres.Trivalent
public import LeanK6.Rigidity.Boundary.Tangent
public import LeanK6.Moduli.RootStacks.AnalyticComparison.FiberTransport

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
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped Classical RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace Slice
variable {f : Twisted m r →* Twisted n r} (F G : Slice hm hn f)
    (ρ : Twisted n r →* Module.End ℂ V) (ss : Semisimple ρ) (a : H1 ρ)

include ss in
theorem carry_zero {D : Type} [Groupoid.{0} D] (U : Gluing D hm hn f) {d d' : D}
    (hF : F.base = atPoint U.total d) (hG : G.base = atPoint U.total d') (γ : d ⟶ d') (h : Cochain.restrict ρ f a = 0)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    Tangent.pullForm G.chart (s:=stack r hm) (t:=stack r hn) G.hol
      ((stack r hn).form ρ a) p v = 0 := by
  have tt := semisimple hn ρ ss
  have z := (F.restriction_iff ρ a).mpr h
  have u := (atLift_zero_iff hm _ (F.geometric.semisimple _ tt) _).mpr z
  have t := U.geometric_along F G hF hG γ _ tt (descend hn ρ a) p v
  rw [u,map_zero] at t
  have b := ((system hn ρ).parallel (inv (G.compare p))).injective (t.trans (map_zero _).symm)
  exact (read_field hn ρ ss a (G.lift p) (G.direction p v)).symm.trans
    ((congrArg (read hn ρ (G.lift p)) b).trans (map_zero _))

end Slice

variable (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)
    (ρ : Twisted m r →* Module.End ℂ V) (ss : Semisimple ρ) (a : H1 ρ)

theorem left_at (q : Labelled (small e d) r) :
    (faceLeft e d hm q).base = atPoint (rootFace e d r) (rootPoint q.proj) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y b
  exact heq_of_eq (face_left_map e d hm q b).symm

def leftFamily (r : ℕ) [NeZero r] : Gluing (rootAtlas (small e d) r).Orb (big_two e d) hm
    ((faceHom r e d).comp (MonoidHom.inl _ _)) where
  total := rootFace e d r
  built := .mark (.clutch (boundaryJoin e d) (big_two e d) (small_two e d) hm)
    hm (position e d).braid
  lifts z := by
    rw [← Gluing.projects z]
    let q := Gluing.representative z
    exact ⟨faceLeft e d hm q,left_at e d hm q⟩

def reverseFace (r : ℕ) [NeZero r] :
    (rootAtlas (small e d) r).Orb × (rootAtlas (big e d) r).Orb ⥤ (rootAtlas m r).Orb :=
  (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ rootFace e d r

theorem right_at (p : Labelled (big e d) r) :
    (faceRight e d hm p).base = atPoint (reverseFace e d r) (rootPoint p.proj) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y b
  exact heq_of_eq (face_right_map e d hm p b).symm

def rightFamily (r : ℕ) [NeZero r] : Gluing (rootAtlas (big e d) r).Orb (small_two e d) hm
    ((faceHom r e d).comp (MonoidHom.inr _ _)) where
  total := reverseFace e d r
  built := .mark (.reverse (boundaryJoin e d) (big_two e d) (small_two e d) hm)
    hm (position e d).braid
  lifts z := by
    rw [← Gluing.projects z]
    let p := Gluing.representative z
    exact ⟨faceRight e d hm p,right_at e d hm p⟩

include ss in
theorem fixed_slices (x₀ : Labelled (big e d) r) (y₀ : Labelled (small e d) r)
    (ha : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inl _ _)) a = 0)
    (hb : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inr _ _)) a = 0) :
    (system hm ρ).pullH (rootFace e d r) (descend hm ρ a) = 0 := by
  let s := stack r (big_two e d)
  let t := stack r (small_two e d)
  have hf := labelled_face_alg e d r hm
  apply (face_class_iff e d hm ρ a).mpr
  refine Tangent.class_zero_of_slices s t _ (theory.semisimple hf ρ ss)
    (Cochain.restrict ρ (labelledFace e d r).hom a) ?_ ?_
  · intro y x v
    refine (Tangent.pull_through (s:=s) (t:=s.prod t) (u:=stack r hm) hf
      (theory.alg_left s t y) ρ ss a x v).trans ?_
    exact (faceLeft e d hm y₀).carry_zero (faceLeft e d hm y) ρ ss a
      (leftFamily e d hm r) (left_at e d hm y₀) (left_at e d hm y)
      ((root_paths (small_two e d) y₀ y).symm 1) ha x v
  · intro x y v
    refine (Tangent.pull_through (s:=t) (t:=s.prod t) (u:=stack r hm) hf
      (theory.alg_right s t x) ρ ss a y v).trans ?_
    exact (faceRight e d hm x₀).carry_zero (faceRight e d hm x) ρ ss a
      (rightFamily e d hm r) (right_at e d hm x₀) (right_at e d hm x)
      ((root_paths (big_two e d) x₀ x).symm 1) hb y v

def trivalentPair (e : m+1 = n) (d : Partition n) (r : ℕ) [NeZero r] :
    {x : Moduli.Partitions.Sources e d r // Moduli.Trivalent x.1 ∧ Moduli.Trivalent x.2} :=
  ⟨(Moduli.trivalent _ _,Moduli.trivalent _ _),Moduli.is_trivalent _ _,Moduli.is_trivalent _ _⟩

include ss in
theorem trivalent_slices
    (ha : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inl _ _)) a = 0)
    (hb : Cochain.restrict ρ ((faceHom r e d).comp (MonoidHom.inr _ _)) a = 0) :
    (system hm ρ).pullH (rootFace e d r) (descend hm ρ a) = 0 :=
  fixed_slices e d hm ρ ss a (trivalentPair e d r).val.1 (trivalentPair e d r).val.2 ha hb

end LeanK6.Divisibility.RootForms
end
