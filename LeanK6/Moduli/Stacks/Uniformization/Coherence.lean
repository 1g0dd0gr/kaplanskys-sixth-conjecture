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

public import LeanK6.Moduli.Stacks.Uniformization.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

theorem spread {p : o ⟶ x} {q : o ⟶ y} {φ : D.E → D.E} {N : Set D.E}
    (d : Changes A (D.coord x) (D.coord y) N φ) {s : D.E} (hs : s ∈ N)
    (e : (p ≫ D.leg x (φ s)) ≫ A.jump (d.app s hs) = q ≫ D.leg y s) :
    ∀ t ∈ N, D.axis p (φ t) = D.axis q t := by
  intro t ht
  apply (same_iff _ _).mpr
  refine ⟨d.app t ht,?_⟩
  have j := d.move hs ht e
  rw [Category.assoc p, Category.assoc q,D.leg_add,D.leg_add] at j
  exact j

theorem overlap {p : o ⟶ x} {q : o ⟶ y} {u v : D.E}
    (hu : u ∈ D.domain x) (hv : v ∈ D.domain y) (e : D.axis p u = D.axis q v) :
    ∃ (φ : D.E → D.E) (N : Set D.E), IsOpen N ∧ v ∈ N ∧ N ⊆ D.domain y ∧ φ v = u ∧
      ContDiffOn ℂ ∞ φ N ∧ MapsTo φ N (D.domain x) ∧ (∀ z ∈ N, D.axis q z = D.axis p (φ z)) ∧
      ∀ z ∈ N, D.a (A.point x) (φ z) = (fderiv ℂ φ z).comp
        ((D.a (A.point y) z).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z))) := by
  obtain ⟨a,ha⟩ := (same_iff _ _).mp e
  obtain ⟨φ,N,k,d,rfl,hd,op,sub,s,m,b⟩ := D.change (A.point x) (A.point y) u hu v hv a
  have h : d.app v k = a := eq_of_heq hd
  subst a
  exact ⟨φ,N,op,k,sub,rfl,s,m,fun t ht => (D.spread d k ha t ht).symm,b⟩

theorem local_orbit {p q : o ⟶ x} {u v : D.E} (hu : u ∈ D.domain x)
    (hv : v ∈ D.domain x) (e : D.axis p u = D.axis q v) :
    ∃ T : D.group (A.point x), T.val v = u ∧ ∀ z ∈ D.domain x, D.axis p (T.val z) = D.axis q z := by
  obtain ⟨a,ha⟩ := (same_iff _ _).mp e
  obtain ⟨T,d,rfl,hd⟩ := D.isotropy (A.point x) u hu v hv a
  have h : d.app v hv = a := eq_of_heq hd
  subst a
  exact ⟨T,rfl,D.spread d hv ha⟩

theorem centre_of_overlap {p q : o ⟶ x} {u v : D.E} (hu : u ∈ D.domain x)
    (hv : v ∈ D.domain x) (e : D.axis p u = D.axis q v) : arrive p = arrive q := by
  obtain ⟨T,_,h⟩ := D.local_orbit hu hv e
  have j := h 0 (D.zero x)
  rwa [map_zero,D.axis_zero,D.axis_zero] at j

end Normal

end LeanK6.Divisibility.Uniformization
end

