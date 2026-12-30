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

public import LeanK6.Rigidity.BoundaryForms.Detection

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

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted m r →* Module.End ℂ V) (a : H1 ρ)

theorem model_zero_iff {A : Cover} (f : Cover.Map A (labelled m r)) (p : Point A) :
    ((system hm ρ).pull (rootModel hm)).pullH (Point.map f)
      ((system hm ρ).pullH (rootModel hm) (descend hm ρ a)) = 0 ↔
      Cochain.restrict ρ f.hom a = 0 := by
  let P := (trivialization hm ρ).restrict (Point.map f)
  have inj : Function.Injective P.pushH :=
    Chart.class_injective P (fun x => (read hm ρ ((Point.map f).obj x).lift).bijective)
  rw [← map_eq_zero_iff P.pushH inj]
  have e := (trivialization hm ρ).restrictH (Point.map f)
    ((system hm ρ).pullH (rootModel hm) (descend hm ρ a))
  change _ = P.pushH _ at e
  rw [trivialize_class] at e
  rw [← e,← map_eq_zero_iff _ (Point.restrict_injective _ p),Point.pull_class,Point.frame_restrict]
  rfl

theorem face_class_iff :
    (system hm ρ).pullH (rootFace e d r) (descend hm ρ a) = 0 ↔
      Cochain.restrict ρ (faceHom r e d) a = 0 := by
  obtain ⟨x⟩ := (spheres r).exists_point _ (big_two e d)
  obtain ⟨y⟩ := (spheres r).exists_point _ (small_two e d)
  exact (root_face_zero e d hm _ _).trans (model_zero_iff hm ρ a (chosenFace e d r hm) ⟨(x,y)⟩)

include hm in
theorem face_principal (p : Period ℂ (Twisted m r) V) (ss : Semisimple p.T)
    (ha : ((p.pull (faceHom r e d)).pull (MonoidHom.inl _ _)).Principal)
    (hb : ((p.pull (faceHom r e d)).pull (MonoidHom.inr _ _)).Principal) :
    (p.pull (faceHom r e d)).Principal := by
  apply (restriction_zero p (faceHom r e d)).mp
  apply (face_class_iff e d hm p.T (cls p)).mp
  exact face_zero e d hm p.T (cls p) ss
    ((restriction_zero p _).mpr ha) ((restriction_zero p _).mpr hb)

variable {G : Type} [Group G] (τ : G →* Module.End ℂ V) (f : Twisted m r →* G)

def orderedPull : H1 τ →ₗ[ℂ] (system hm (τ.comp f)).H :=
  (descend hm (τ.comp f)).comp (Cochain.restrict τ f)

theorem orderedPull_zero [Finite (G ⧸ f.range)] (a : H1 τ) :
    orderedPull hm τ f a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have w := (descend_zero hm (τ.comp f) (Cochain.restrict τ f a)).mp h
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    let p := Cochain.rep τ z
    apply (class_zero p).mpr
    apply p.finite_index f.range
    obtain ⟨v,hv⟩ := (restriction_zero p f).mp w
    refine ⟨v,?_⟩
    rintro ⟨g,b,hb⟩
    subst g
    exact hv b
  · rintro rfl
    exact map_zero _

theorem orderedPull_injective [Finite (G ⧸ f.range)] : Function.Injective (orderedPull hm τ f) := by
  intro a b h
  apply sub_eq_zero.mp
  rw [← orderedPull_zero hm τ f,map_sub,h,sub_self]


end LeanK6.Divisibility.RootForms
end
