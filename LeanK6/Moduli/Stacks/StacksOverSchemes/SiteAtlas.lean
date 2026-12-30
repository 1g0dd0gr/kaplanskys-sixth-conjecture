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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteCoverIff
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PresentAffine
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Geometry
public import LeanK6.Moduli.Stacks.EtaleCharts.Equivalence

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

structure SmoothChart (X : Space.{u,v}) extends Diagonal X where
  dim : ℕ
  smooth : Algebra.Smooth ℂ U.Coord
  rank : ∀ x : U.C, TangentDim U x dim
  source : s.pullCoord.toRingHom.Etale
  target : t.pullCoord.toRingHom.Etale
  diagonal : (s.pair t).pullCoord.toRingHom.Finite
  proper : ProperByValuations s t

variable {X : Space.{u,v}} {ι : Type}

def SmoothChart.rep (c : SmoothChart X) : Representable X where
  toDiagonal := c.toDiagonal
  dim := c.dim
  objects := (Smooth.iff_algebraic _ _).mpr ⟨c.smooth,c.rank⟩
  arrows := ((Smooth.iff_algebraic _ _).mpr ⟨c.smooth,c.rank⟩).of_etale c.s c.source
  source := Etale.of_ringHomEtale _ c.source
  target := Etale.of_ringHomEtale _ c.target
  diagonal := c.diagonal
  proper := c.proper

def Representable.algebraic (c : Representable X) : SmoothChart X where
  toDiagonal := c.toDiagonal
  dim := c.dim
  smooth := c.objects.algebraic
  rank := c.objects.tangentDim
  source := c.source.ringHomEtale c.arrows c.objects
  target := c.target.ringHomEtale c.arrows c.objects
  diagonal := c.diagonal
  proper := c.proper

def chartEquiv (X : Space.{u,v}) : SmoothChart X ≃ Representable X where
  toFun := SmoothChart.rep
  invFun := Representable.algebraic
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : Type} [CommRing K] [Algebra ℂ K]

structure TestLift (c : Diagonal X) (x : X.fiber K) where
  T : CommAlgCat.{0} ℂ
  p : K →ₐ[ℂ] T
  etale : p.toRingHom.Etale
  z : c.U.Pt T
  iso : c.a.obj z ⟶ (X.pull p).obj x

def IsAtlas (c : ι → Diagonal X) : Prop :=
  ∀ (K : Type) [CommRing K] [Algebra ℂ K] (x : X.fiber K),
    ∃ W : ∀ i, TestLift (c i) x, ∀ m : Ideal K, m.IsPrime →
      ∃ i, ∃ q : Ideal (W i).T, q.IsPrime ∧ q.comap (W i).p.toRingHom = m

namespace TestLift

variable {c : Diagonal X} {x : X.fiber K} (w : TestLift c x)

def liftAlong {L : Type} [CommRing L] [Algebra ℂ L] (e : w.T →ₐ[ℂ] L) :
    c.a.obj (Affine.push e w.z) ⟶ (X.pull (e.comp w.p)).obj x :=
  inv (c.a.base e w.z) ≫ (X.pull e).map w.iso ≫ inv ((X.chain w.p e).app x)

end TestLift


end LeanK6.Divisibility.Algebraic.Fibered
end
