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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbMap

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

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

def complexSlice (d : D.points) : A.ComplexOrb ⥤ Z.ComplexOrb :=
  atPoint (complexMap f) (D.complexPoints.obj d)

def complexTrajectory {d e : D.points} (γ : D.Path d e) :
    complexSlice f d ⟶ complexSlice f e :=
  alongPath (complexMap f) (D.complexPath γ)

theorem complexTrajectory_app {d e : D.points} (γ : D.Path d e) (x : A.points) :
    (complexTrajectory f γ).app (A.complexPoints.obj x) =
      Z.complexPath (imagePath f x γ) :=
  complexMap_vertical f x γ

def complexComparison (d : D.points) :
    A.toOrb ⋙ slice f (D.asVertex.obj d) ≅ complexSlice f d ⋙ Z.toOrb :=
  NatIso.ofComponents (fun x => asIso (compareAt f (A.toPoint x) d)) (by
    intro x y p
    let q : A.Path (A.toPoint x) (A.toPoint y) := p
    change (slice f (D.asVertex.obj d)).map q ≫ compareAt f (A.toPoint y) d =
      compareAt f (A.toPoint x) d ≫ mapPath f q (d := d) (e := d) (𝟙 _)
    have h : trajectory f (d := D.asVertex.obj d) (d' := D.asVertex.obj d) (𝟙 _) =
        𝟙 (slice f (D.asVertex.obj d)) := (present f).family.map_id _
    rw [mapPath,h,NatTrans.id_app,Category.id_comp,IsIso.hom_inv_id_assoc])

theorem complexComparison_naturality {d e : D.points} (γ : D.Path d e) (x : A.ComplexOrb) :
    (trajectory f γ).app (A.toOrb.obj x) ≫ (complexComparison f e).hom.app x =
      (complexComparison f d).hom.app x ≫ Z.toOrb.map ((complexTrajectory f γ).app x) := by
  change _ ≫ compareAt f (A.toPoint x) e =
    compareAt f (A.toPoint x) d ≫ Z.toOrb.map
      ((complexTrajectory f γ).app (A.complexPoints.obj (A.toPoint x)))
  rw [complexTrajectory_app,Z.toOrb_path,imagePath,IsIso.hom_inv_id_assoc]
  rfl

variable (L : LocalSystem Z.ComplexOrb) (E : LocalSystem Z.Orb) (ss : E.Semisimple)
    (ω : Z.OneForm E) (hω : Z.Canonical E ss ω) {d e : D.points} (γ : D.Path d e)

def complexParallel : (L.pull (complexSlice f d)).Flat (L.pull (complexSlice f e)) :=
  L.forward (complexTrajectory f γ)

def complexInverse : (L.pull (complexSlice f e)).Flat (L.pull (complexSlice f d)) :=
  L.backward (complexTrajectory f γ)

theorem complex_flat_iso :
    let P := complexParallel f L γ
    let Q := complexInverse f L γ
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨L.backward_forward _,L.forward_backward _⟩

theorem complex_prism (a : L.H) :
    (complexParallel f L γ).pushH (L.pullH (complexSlice f d) a) =
      L.pullH (complexSlice f e) a :=
  L.prism_class _ _

theorem complexParallel_app (x : A.points) (v : L.fiber (Z.complexPoints.obj (stackValue f x d))) :
    (complexParallel f L γ).app (A.complexPoints.obj x) v =
      L.parallel (Z.complexPath (imagePath f x γ)) v := by
  change L.parallel ((complexTrajectory f γ).app (A.complexPoints.obj x)) v = _
  rw [complexTrajectory_app]
  rfl

include ss in
theorem complex_semisimple : (E.pull Z.toOrb).Semisimple :=
  fun x => ss (Z.toOrb.obj x)

include ss in
theorem complexSlice_semisimple (d : D.points) :
    ((E.pull Z.toOrb).pull (complexSlice f d)).Semisimple := by
  intro x
  have h : ((E.pull (slice f (D.asVertex.obj d))).pull A.toOrb).Semisimple :=
    complex_semisimple _ (semisimple f E ss (D.asVertex.obj d))
  exact (h x).transport (E.parallel ((complexComparison f d).hom.app x))
    (fun p v => (E.forward (complexComparison f d).hom).natural p v)

theorem complexParallel_at (x : A.points)
    (v : E.fiber (Z.asVertex.obj (stackValue f x d))) :
    (complexParallel f (E.pull Z.toOrb) γ).app (A.complexPoints.obj x) v =
      E.parallel (imagePath f x γ) v :=
  complexParallel_app f (E.pull Z.toOrb) γ x v

include hω in
theorem lemma_4_1_complex_at (x : A.points) (v : A.Tangent x) :
    pullAt f E ω e x v =
      (complexParallel f (E.pull Z.toOrb) γ).app (A.complexPoints.obj x) (pullAt f E ω d x v) :=
  (lemma_4_1_at f E ss ω hω γ x v).trans (complexParallel_at f E γ x _).symm

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
