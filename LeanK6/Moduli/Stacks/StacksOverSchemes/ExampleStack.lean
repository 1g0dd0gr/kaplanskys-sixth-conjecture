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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Example
public import LeanK6.Moduli.Stacks.StacksOverSchemes.OrderedMarkings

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

namespace Example
open Orbifold LeanK6.PeriodMaps

abbrev components (_ : Unit) := chart.toDiagonal

theorem atlas : IsAtlas components := by
  intro K _ _ x
  refine ⟨fun _ =>
    ⟨CommAlgCat.of ℂ K,AlgHom.id ℂ K,?_,Affine.push (Algebra.ofId ℂ K) pointC,hom _ _⟩,?_⟩
  · exact RingHom.Etale.of_bijective (f := (AlgHom.id ℂ K).toRingHom) Function.bijective_id
  · intro m hm
    exact ⟨(),m,hm,rfl⟩

theorem distinct : Distinct components := by
  intro _ _ _ i j _ _ _
  exact Subsingleton.elim i j

theorem stack_proper : terminal.space.Proper :=
  (atlas.proper_iff distinct).mpr ⟨fun _ => chart.diagonal,fun _ => chart.proper⟩

def algebraic : SmoothProperEtaleStack.{0,0} where
  X := terminal
  I := Unit
  chart := components
  atlas := atlas
  distinct := distinct
  dim _ := 0
  smooth _ := point_smooth.algebraic
  rank _ := point_smooth.tangentDim
  source _ := chart.algebraic.source
  target _ := chart.algebraic.target
  proper := stack_proper

def kahler : PositiveFormStack.{0,0} where
  toSmoothProperEtaleStack := algebraic
  connected i := chart.presentation.orbit_connected_iff.mpr
    ⟨geometry.inhabited i,geometry.connected i⟩
  metric i := geometry.kahler i

def morphism : kahler.Map kahler kahler := map

def origin : kahler.points := Discrete.mk ()

def constantLine : PositiveFormStack.Points.System kahler where
  fiber _ := ℂ
  T _ := LinearMap.id
  id _ _ := rfl
  comp _ _ _ := rfl

theorem line_semisimple : constantLine.Semisimple :=
  fun _ => Harmonic.semisimple_scalar

open PositiveFormStack.Points

def form : Form kahler constantLine := harmonic constantLine line_semisimple 0

theorem instantiate {d e : kahler.points} (γ : kahler.stack.Path d e) :
    pullback (A := kahler) (D := kahler) (Z := kahler) morphism constantLine form e =
      applyFlat (parallel (A := kahler) morphism constantLine γ)
        (pullback (A := kahler) (D := kahler) morphism constantLine form d) :=
  PositiveFormStack.Points.lemma_4_1 (A := kahler) (D := kahler) (Z := kahler)
    morphism constantLine line_semisimple form ⟨0,rfl⟩ γ

end Example


end LeanK6.Divisibility.Algebraic.Fibered
end
