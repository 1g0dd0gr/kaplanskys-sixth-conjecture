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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Realization
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Representable
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site
public import LeanK6.Moduli.Stacks.Presentations.Pullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {ι : Type}

structure Neighborhoods (d : ι → Representable X) (S : Affine) (n : ℕ) where
  W : ι → Affine
  smooth : ∀ i, Smooth (W i) n
  p : ∀ i, Regular (W i) S
  etale : ∀ i, Etale (p i)
  cover : ∀ x : S.C, ∃ i, ∃ w, (p i).map w = x
  z : ∀ i, Regular (W i) (d i).U

def Covered (d : ι → Representable X) : Prop :=
  ∀ (S : Affine) (n : ℕ), Smooth S n → ∀ x : X.fiber S.Coord,
    ∃ V : Neighborhoods d S n, ∀ i, Nonempty
      ((d i).a.obj ((V.z i).app (V.W i).universal) ⟶ (X.pull (V.p i).pullCoord).obj x)

theorem Covered.lifts {d : ι → Representable X} (h : Covered d)
    {S : Affine} {n : ℕ} (s : Smooth S n) (b : Family X S) :
    ∃ V : Neighborhoods d S n, ∀ i, Nonempty (Lift (d i).a b (V.p i) (V.z i)) := by
  obtain ⟨V,v⟩ := h S n s (b.obj S.universal)
  refine ⟨V,fun i => ?_⟩
  obtain ⟨e⟩ := v i
  exact ⟨Lift.ofUniversal (e ≫ b.atUniversal (V.p i))⟩

theorem Covered.onto {d : ι → Representable X} (h : Covered d) (s : X.Coherent) (x : X.fiber ℂ) :
    ∃ i, ∃ y : (d i).U.C, Nonempty ((d i).a.obj y ⟶ x) := by
  obtain ⟨V,v⟩ := h.lifts point_smooth (Space.constant s x)
  obtain ⟨i,w,_⟩ := V.cover pointC
  obtain ⟨z⟩ := Space.constant_at s x ((V.p i).map w)
  obtain ⟨t⟩ := v i
  exact ⟨i,(V.z i).map w,⟨t.app w ≫ z⟩⟩

structure Geometry (X : Space.{u,v}) where
  I : Type
  [finite : Finite I]
  chart : I → Representable X
  covers : Covered chart
  disjoint : ∀ i j (x : (chart i).U.C) (y : (chart j).U.C),
    ((chart i).a.obj x ⟶ (chart j).a.obj y) → i = j
  inhabited : ∀ i, Nonempty (chart i).presentation.Obj
  connected : ∀ i, ∀ x y : (chart i).presentation.Obj,
    Nonempty ((chart i).presentation.atlas.vertex x ⟶ (chart i).presentation.atlas.vertex y)
  kahler : ∀ i, ClosedHermitianForm (chart i).presentation

attribute [instance] Geometry.finite

def Geometry.dm (G : Geometry X) : MetricPresentation where
  I := G.I
  part i := (G.chart i).presentation
  metric := G.kahler

end LeanK6.Divisibility.Algebraic.Fibered
end
