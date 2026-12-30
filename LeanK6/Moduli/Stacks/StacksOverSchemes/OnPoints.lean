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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Equation
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrb
public import LeanK6.Moduli.Stacks.Orbifolds.ClassEquivalence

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

namespace PositiveFormStack.Points
open Orbifold

abbrev System (T : PositiveFormStack.{u,v}) := LocalSystem T.stack.ComplexOrb

abbrev Form (T : PositiveFormStack.{u,v}) (E : System T) := T.stack.ComplexOneForm E

variable {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z) (E : System Z)

def classEquiv : E.H ≃ₗ[ℂ] (Z.stack.toAtlas E).H :=
  E.classEquivalence Z.stack.complexEquivalence.symm

variable (ss : E.Semisimple)

def harmonic (a : E.H) : Form Z E :=
  Z.stack.dm.harmonic (Z.stack.toAtlas E) (Z.stack.toAtlas_semisimple E ss) (classEquiv E a)

def Canonical (ω : Form Z E) : Prop := ∃ a : E.H, ω = harmonic E ss a

theorem canonical_iff (ω : Form Z E) :
    Canonical E ss ω ↔ Z.stack.ComplexCanonical E ss ω := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨classEquiv E a,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := (classEquiv E).surjective a
    exact ⟨b,rfl⟩

abbrev value (x : A.points) (d : D.points) : Z.points := Stack.stackValue (asMap f) x d

abbrev atPoint (d : D.points) : A.stack.ComplexOrb ⥤ Z.stack.ComplexOrb :=
  Stack.complexSlice (asMap f) d

def evaluate (ω : Form Z E) (x : Z.points) (u : Z.tangent x) :
    E.fiber (Z.stack.complexPoints.obj x) :=
  (Z.stack.fromAtlas E).app _ (Z.evalJet ω x u)

abbrev Fields (A : PositiveFormStack.{u,v}) (M : System A) :=
  ∀ x : A.points, A.tangent x → M.fiber (A.stack.complexPoints.obj x)

def pullback (ω : Form Z E) (d : D.points) : Fields A (E.pull (atPoint f d)) :=
  fun x u => evaluate E ω (value f x d) (differential f x d u)

def applyFlat {M N : System A} (P : M.Flat N) (η : Fields A M) : Fields A N :=
  fun x u => P.app (A.stack.complexPoints.obj x) (η x u)

variable {d d' : D.points} (γ : D.stack.Path d d')

def parallel : (E.pull (atPoint f d)).Flat (E.pull (atPoint f d')) :=
  Stack.complexParallel (asMap f) E γ

theorem flat_iso :
    ∃ Q : (E.pull (atPoint f d')).Flat (E.pull (atPoint f d)),
      (∀ x v, Q.app x ((parallel f E γ).app x v) = v) ∧
      (∀ x v, (parallel f E γ).app x (Q.app x v) = v) :=
  ⟨Stack.complexInverse (asMap f) E γ,Stack.complex_flat_iso (asMap f) E γ⟩

end PositiveFormStack.Points


end LeanK6.Divisibility.Algebraic.Fibered
end
