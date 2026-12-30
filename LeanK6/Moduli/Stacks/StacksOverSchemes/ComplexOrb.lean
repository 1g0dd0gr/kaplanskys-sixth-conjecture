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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbArrow
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v

namespace Stack
open Orbifold
open scoped CategoryTheory.Prod Classical

section

variable (T : Stack.{u,v}) (L : LocalSystem T.ComplexOrb)

def toAtlas : LocalSystem T.Orb := L.pull T.complexEquivalence.inverse

theorem toAtlas_semisimple (ss : L.Semisimple) : (T.toAtlas L).Semisimple :=
  fun x => (ss _).onto (f := T.complexEquivalence.inverse.mapVertexGroup x)
    (fun g => T.complexEquivalence.inverse.map_surjective g)

def fromAtlas : ((T.toAtlas L).pull T.toOrb).Flat L :=
  L.backward T.complexEquivalence.unitIso.hom

def fromAtlasInverse : L.Flat ((T.toAtlas L).pull T.toOrb) :=
  L.forward T.complexEquivalence.unitIso.hom

theorem fromAtlas_iso :
    let P := T.fromAtlas L
    let Q := T.fromAtlasInverse L
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨L.forward_backward T.complexEquivalence.unitIso.hom,
    L.backward_forward T.complexEquivalence.unitIso.hom⟩

abbrev ComplexOneForm := T.OneForm (T.toAtlas L)

abbrev ComplexCanonical (ss : L.Semisimple) (ω : T.ComplexOneForm L) :=
  T.Canonical (T.toAtlas L) (T.toAtlas_semisimple L ss) ω

end

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

variable (L : LocalSystem Z.ComplexOrb) (ss : L.Semisimple) (ω : Z.ComplexOneForm L)
    (hω : Z.ComplexCanonical L ss ω) {d e : D.points} (γ : D.Path d e)

def fromAtlasAt (d : D.points) :
    (((Z.toAtlas L).pull Z.toOrb).pull (complexSlice f d)).Flat (L.pull (complexSlice f d)) where
  app x := (Z.fromAtlas L).app ((complexSlice f d).obj x)
  natural p v := (Z.fromAtlas L).natural ((complexSlice f d).map p) v

theorem fromAtlasAt_parallel (x : A.ComplexOrb)
    (v : (((Z.toAtlas L).pull Z.toOrb).pull (complexSlice f d)).fiber x) :
    (fromAtlasAt f L e).app x
        ((complexParallel f ((Z.toAtlas L).pull Z.toOrb) γ).app x v) =
      (complexParallel f L γ).app x ((fromAtlasAt f L d).app x v) :=
  (Z.fromAtlas L).natural (Groupoid.inv ((complexTrajectory f γ).app x)) v

def pullOnPoints (d : D.points) : A.ComplexForm (L.pull (complexSlice f d)) :=
  A.complexTransport (fromAtlasAt f L d) (complexPullback f (Z.toAtlas L) ω d)

theorem pullOnPoints_at (d : D.points) (x : A.points) (v : A.Tangent x) :
    pullOnPoints f L ω d (A.complexPoints.obj x) v =
      (Z.fromAtlas L).app (Z.complexPoints.obj (stackValue f x d))
        (pullAt f (Z.toAtlas L) ω d x v) := rfl

include ss in
theorem semisimple_on_points (d : D.points) : (L.pull (complexSlice f d)).Semisimple := by
  intro x
  let z := (complexSlice f d).obj x
  let r := Z.complexEquivalence.unitIso.hom.app z
  exact (complexSlice_semisimple f (Z.toAtlas L) (Z.toAtlas_semisimple L ss) d x).transport
    (L.parallel r).symm (fun p v => (fromAtlasAt f L d).natural p v)

include hω

theorem lemma_4_1_points :
    pullOnPoints f L ω e =
      A.complexTransport (complexParallel f L γ) (pullOnPoints f L ω d) := by
  unfold pullOnPoints
  rw [lemma_4_1_complex f (Z.toAtlas L) (Z.toAtlas_semisimple L ss) ω hω γ]
  funext x
  apply LinearMap.ext
  exact fun v => fromAtlasAt_parallel f L γ x (complexPullback f (Z.toAtlas L) ω d x v)

theorem lemma_4_1_points_at (x : A.points) (v : A.Tangent x) :
    pullOnPoints f L ω e (A.complexPoints.obj x) v =
      L.parallel ((complexMap f).map (𝟙 (A.complexPoints.obj x) ×ₘ D.complexPath γ))
        (pullOnPoints f L ω d (A.complexPoints.obj x) v) := by
  rw [lemma_4_1_points f L ss ω hω γ]
  rfl

theorem points_arrow (g : d ⟶ e) (x : A.points) (v : A.Tangent x) :
    pullOnPoints f L ω e (A.complexPoints.obj x) v =
      L.parallel (Z.complexPoints.map (stackArrow f (𝟙 x) g))
        (pullOnPoints f L ω d (A.complexPoints.obj x) v) := by
  rw [← complexMap_arrow,A.complexPoints.map_id]
  exact lemma_4_1_points_at f L ss ω hω (D.asVertex.map g) x v

theorem points_automorphism (g : d ⟶ d) (x : A.points) (v : A.Tangent x) :
    L.parallel (Z.complexPoints.map (stackArrow f (𝟙 x) g))
        (pullOnPoints f L ω d (A.complexPoints.obj x) v) =
      pullOnPoints f L ω d (A.complexPoints.obj x) v :=
  (points_arrow f L ss ω hω g x v).symm

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
