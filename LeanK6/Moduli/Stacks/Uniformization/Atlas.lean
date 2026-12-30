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

public import LeanK6.Moduli.Stacks.Uniformization.Changes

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

structure Normal (A : Orbifold.Atlas) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [fin : FiniteDimensional ℂ E]
  c : A.Obj → C(E,A.Obj)
  r : A.Obj → ℝ
  a : A.Obj → E → E →L[ℂ] E
  pos : ∀ p, 0 < r p
  centre : ∀ p, c p 0 = p
  embedding : ∀ p, Topology.IsOpenEmbedding ((ball 0 (r p)).domRestrict (c p))
  group : A.Obj → Subgroup (E ≃ₗᵢ[ℂ] E)
  [finite : ∀ p, Finite (group p)]
  [inertia : ∀ p : A.Obj, Finite (p ⟶ p)]
  isotropy : ∀ p, ∀ x ∈ ball (0 : E) (r p), ∀ y, ∀ hy : y ∈ ball (0 : E) (r p),
    ∀ f : c p x ⟶ c p y, ∃ T : group p,
      ∃ D : Changes A (c p) (c p) (ball 0 (r p)) T.val,
        T.val y = x ∧ HEq (D.app y hy) f
  smooth : ∀ p, ContDiffOn ℝ ∞ (a p) (ball 0 (r p))
  symm : ∀ p, ∀ x ∈ ball (0 : E) (r p), ∀ v w, Inner.inner ℂ (a p x v) w = Inner.inner ℂ v (a p x w)
  posdef : ∀ p, ∀ x ∈ ball (0 : E) (r p), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (a p x v) v).re
  one : ∀ p, a p 0 = 1
  flat : ∀ p, fderiv ℝ (a p) 0 = 0
  change : ∀ p q, ∀ x ∈ ball (0 : E) (r p), ∀ y ∈ ball (0 : E) (r q),
    ∀ f : c p x ⟶ c q y, ∃ (φ : E → E) (N : Set E) (h : y ∈ N)
      (D : Changes A (c p) (c q) N φ), φ y = x ∧ HEq (D.app y h) f ∧
      IsOpen N ∧ N ⊆ ball 0 (r q) ∧ ContDiffOn ℂ ∞ φ N ∧ MapsTo φ N (ball 0 (r p)) ∧
      ∀ z ∈ N, a p (φ z) = (fderiv ℂ φ z).comp
        ((a q z).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z)))
  separated : IsClosed {p : A.Obj × A.Obj | Nonempty (p.1 ⟶ p.2)}
  compact : ∃ K : Set A.Obj, IsCompact K ∧ ∀ p : A.Obj, ∃ q ∈ K, Nonempty (p ⟶ q)

attribute [instance] Normal.normed Normal.inner Normal.fin Normal.finite

namespace Normal
variable (D : Normal A)

def domain (x : A.Orb) : Set D.E := ball 0 (D.r (A.point x))

theorem zero (x : A.Orb) : (0 : D.E) ∈ D.domain x := mem_ball_self (D.pos _)

def coord (x : A.Orb) := D.c (A.point x)

def ref (x : A.Orb) : A.point x ⟶ D.coord x 0 := eqToHom (D.centre _).symm

def leg (x : A.Orb) (z : D.E) : x ⟶ A.vertex (D.coord x z) :=
  A.jump (D.ref x) ≫ (chart (A:=A) (D.coord x)).edge 0 z

theorem leg_zero (x : A.Orb) : D.leg x 0 = A.jump (D.ref x) := by
  rw [leg, Plot.refl]
  exact Category.comp_id _

theorem leg_add (x : A.Orb) (z w : D.E) :
    D.leg x z ≫ (chart (A:=A) (D.coord x)).edge z w = D.leg x w := by
  rw [leg,Category.assoc,Plot.comp,leg]

def axis (p : o ⟶ x) (z : D.E) : Sheet o := arrive (p ≫ D.leg x z)

theorem axis_zero (p : o ⟶ x) : D.axis p 0 = arrive p := by
  rw [axis,leg_zero]
  exact add_jump p _ ⟨_,rfl⟩

theorem shift (p : o ⟶ x) (g : o ⟶ o) (z : D.E) :
    g • D.axis p z = D.axis (g ≫ p) z := by
  rw [axis,translate_arrive,axis,Category.assoc]

end Normal

end LeanK6.Divisibility.Uniformization
end

