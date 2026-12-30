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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Finite covering lifts on the punctured unit disk

Path lifting gives a permutation action on a single fiber. The winding equivalence
and its power formula show that a common positive power kills this action after
pullback along the given map. No regularity of the covering is needed.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

open LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}

namespace DiskLift

private abbrev Fiber (q : X → Y) (y : Y) := {x : X // q x = y}

variable (hq : IsCoveringMap q) {a b c : Y}

/-- Transport along a path by taking the endpoint of the unique lift. -/
private def follow (p : Path a b) (x : Fiber q a) : Fiber q b :=
  ⟨hq.liftPath p.toContinuousMap x.val (p.source.trans x.property.symm) 1,
    (congrFun (hq.liftPath_lifts p.toContinuousMap x.val
      (p.source.trans x.property.symm)) 1).trans p.target⟩

private def lifted (p : Path a b) (x : Fiber q a) : Path x.val (follow hq p x).val :=
  ⟨hq.liftPath p.toContinuousMap x.val (p.source.trans x.property.symm),
    hq.liftPath_zero .., rfl⟩

private theorem lifted_proj (p : Path a b) (x : Fiber q a) (t : I) :
    q (lifted hq p x t) = p t :=
  congrFun (hq.liftPath_lifts p.toContinuousMap x.val (p.source.trans x.property.symm)) t

private theorem follow_eq (p : Path a b) (x : Fiber q a) (u : C(I,X))
    (hu : q ∘ u = p.toContinuousMap) (h₀ : u 0 = x.val) :
    (follow hq p x).val = u 1 := by
  have h := (hq.eq_liftPath_iff' (γ := p.toContinuousMap) (Γ := u)
    (p.source.trans x.property.symm)).mpr ⟨hu, h₀⟩
  exact congrArg (fun v : C(I,X) => v 1) h.symm

private theorem follow_refl (x : Fiber q a) : follow hq (Path.refl a) x = x := by
  apply Subtype.ext
  exact follow_eq hq _ x (ContinuousMap.const I x.val) (funext fun _ => x.property) rfl

private theorem follow_trans (p : Path a b) (s : Path b c) (x : Fiber q a) :
    follow hq (p.trans s) x = follow hq s (follow hq p x) := by
  let u := lifted hq p x
  let v := lifted hq s (follow hq p x)
  apply Subtype.ext
  refine (follow_eq hq _ x (u.trans v).toContinuousMap ?_ (u.trans v).source).trans
    (u.trans v).target
  funext t
  change q ((u.trans v) t) = (p.trans s) t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact lifted_proj hq p x _
  · exact lifted_proj hq s (follow hq p x) _

private theorem follow_hom {p s : Path a b} (h : p.Homotopic s) (x : Fiber q a) :
    follow hq p x = follow hq s x :=
  Subtype.ext (hq.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := p.toContinuousMap) (γ₁ := s.toContinuousMap) h x.val
    (p.source.trans x.property.symm) (s.source.trans x.property.symm))

private theorem follow_symm (p : Path a b) (x : Fiber q a) :
    follow hq p.symm (follow hq p x) = x := by
  rw [← follow_trans, ← follow_hom hq (p := Path.refl a)
    (s := p.trans p.symm) ⟨Path.Homotopy.reflTransSymm p⟩, follow_refl]

private def transport (p : Path a b) : Fiber q a ≃ Fiber q b where
  toFun := follow hq p
  invFun := follow hq p.symm
  left_inv := follow_symm hq p
  right_inv x := by simpa only [Path.symm_symm] using! follow_symm hq p.symm x

attribute [local instance] Path.Homotopic.setoid

/-- The product of two fundamental group elements traverses the right factor first. -/
private def monodromy (y : Y) : FundamentalGroup Y y →* Equiv.Perm (Fiber q y) where
  toFun g := Quotient.lift (fun p : Path y y => transport hq p)
    (fun _ _ h => Equiv.ext (follow_hom hq h)) (unpack g)
  map_one' := Equiv.ext (follow_refl hq)
  map_mul' g h := by
    obtain ⟨p,rfl⟩ := onto g
    obtain ⟨s,rfl⟩ := onto h
    exact Equiv.ext (follow_trans hq s p)

/-- If the induced loops fix the chosen point, their lifts give consistent
endpoints for all paths from the basepoint. -/
private theorem lift_of_fixed {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A,Y)) (a : A) (x : Fiber q (f a))
    (h : ∀ k : FundamentalGroup A a, monodromy hq (f a) (push f.continuous a k) x = x) :
    ∃! g : C(A,X), g a = x.val ∧ ∀ z, q (g z) = f z := by
  suffices H : ∃! g : C(A,X), g a = x.val ∧ q ∘ g = f by
    obtain ⟨g,⟨hg,he⟩,hu⟩ := H
    exact ⟨g, ⟨hg, congrFun he⟩, fun g' h' => hu g' ⟨h'.1, funext h'.2⟩⟩
  apply hq.isLocalHomeomorph.existsUnique_continuousMap_lifts f a x.val x.property
  · intro γ hγ
    obtain ⟨u,hu,h₀⟩ := hq.exists_path_lifts (f.comp γ) x.val
      ((congrArg f hγ).trans x.property.symm)
    exact ⟨u,h₀,hu⟩
  · intro γ γ' u v hγ hγ' hu hv eu ev he
    let p : Path a (γ 1) := ⟨γ,hγ,rfl⟩
    let s : Path a (γ 1) := ⟨γ',hγ',he.symm⟩
    have hl := h (loop (p.trans s.symm))
    change follow hq ((p.trans s.symm).map f.continuous) x = x at hl
    rw [Path.map_trans, ← Path.map_symm, follow_trans] at hl
    have hw : follow hq (p.map f.continuous) x = follow hq (s.map f.continuous) x :=
      (transport hq (s.map f.continuous).symm).injective
        (hl.trans (follow_symm hq (s.map f.continuous) x).symm)
    rw [← follow_eq hq (p.map f.continuous) x u eu hu,
      ← follow_eq hq (s.map f.continuous) x v ev hv, hw]

private theorem hole_pathConnected : PathConnectedSpace Hole := by
  letI : PathConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo 0 1).isPathConnected ⟨_, (rad holeRadius half).property⟩)
  letI : PathConnectedSpace Circle :=
    Function.Surjective.pathConnectedSpace
      (fun z : Circle => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous
  let e := radialHomeo holeRadius holePositive half
  letI : PathConnectedSpace (↥(Set.Ioo (0 : ℝ) 1) × Circle) :=
    ⟨⟨e half⟩, fun u v => ⟨(PathConnectedSpace.somePath u.1 v.1).prod
      (PathConnectedSpace.somePath u.2 v.2)⟩⟩
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

end DiskLift

open DiskLift

/-- One exponent works simultaneously for all choices of a root of the basepoint
and all sheets over its image. Only this one fiber needs to be finite. -/
theorem finite_boundary_lift_at (hq : IsCoveringMap q) (f : C(Hole,Y)) (b : Hole)
    (hfin : Finite {x : X // q x = f b}) :
    ∃ (r : ℕ) (hr : 0 < r), letI : NeZero r := ⟨hr.ne'⟩
      ∀ a : Hole, power r true a = b → ∀ x : X, q x = f b →
        ∃! g : C(Hole,X), g a = x ∧ ∀ z, q (g z) = f (power r true z) := by
  letI : PathConnectedSpace Hole := hole_pathConnected
  letI : LocallyPathConnectedSpace Hole := (window_open true).locallyPathConnectedSpace
  -- Choose the exponent over the fixed value f b, before choosing a root of b.
  let ρ := (monodromy hq (f b)).comp (push f.continuous b)
  obtain ⟨r,hr,kill⟩ := finite_exponent ρ (Set.toFinite _)
  letI : NeZero r := ⟨hr.ne'⟩
  refine ⟨r,hr,?_⟩
  intro a ha x hx
  subst b
  apply lift_of_fixed hq (f.comp (holePower r)) a ⟨x,hx⟩
  intro k
  have comp : push (f.comp (holePower r)).continuous a k =
      push f.continuous (power r true a) (push (power_continuous r true) a k) := by
    obtain ⟨p,rfl⟩ := onto k
    rfl
  -- The induced map sends winding n at a to winding n ^ r at power r true a.
  obtain ⟨n,rfl⟩ := (diskWind a).surjective k
  rw [comp, diskWind_power]
  change ρ (diskWind (power r true a) (n ^ r)) ⟨x,hx⟩ = _
  rw [map_pow, map_pow, kill]
  rfl

/-- A map from the punctured disk lifts through any surjective finite covering after
precomposition with a positive complex power. -/
theorem finite_boundary_lift (hq : IsCoveringMap q) (hsurj : Function.Surjective q)
    (hfin : ∀ y : Y, Finite {x : X // q x = y}) (f : C(Hole,Y)) :
    ∃ (r : ℕ) (hr : 0 < r), letI : NeZero r := ⟨hr.ne'⟩
      ∃ g : C(Hole,X), ∀ z, q (g z) = f (power r true z) := by
  obtain ⟨r,hr,lift⟩ := finite_boundary_lift_at hq f half (hfin (f half))
  letI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨a,ha⟩ := power_onto r true half
  obtain ⟨x,hx⟩ := hsurj (f half)
  obtain ⟨g,⟨_,hg⟩,_⟩ := lift a ha x hx
  exact ⟨r,hr,g,hg⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
