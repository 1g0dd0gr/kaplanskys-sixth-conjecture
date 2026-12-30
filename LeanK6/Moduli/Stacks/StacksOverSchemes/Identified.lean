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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Equivariant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v r s

namespace LeanK6.Divisibility.Orbifold.LocalSystem

variable {A : Type u} {Z : Type r} [Groupoid.{v} A] [Groupoid.{s} Z]

def Flat.comp {L M N : LocalSystem A} (P : M.Flat N) (Q : L.Flat M) : L.Flat N where
  app x := (P.app x).comp (Q.app x)
  natural {x _} p t := (congrArg (P.app x) (Q.natural p t)).trans (P.natural p _)

theorem Flat.comp_pushH {L M N : LocalSystem A} (P : M.Flat N) (Q : L.Flat M) (a : L.H) :
    (P.comp Q).pushH a = P.pushH (Q.pushH a) := by
  obtain ⟨b,rfl⟩ := L.class_surjective a
  rfl

variable (E : LocalSystem Z) {F G : A ⥤ Z} {σ : Z ⥤ Z}
    (α : F ⟶ G ⋙ σ) (P : (E.pull σ).Flat E) (Q : E.Flat (E.pull σ))

def unidentify : (E.pull G).Flat (E.pull F) where
  app x := ((E.backward α).app x).comp (Q.app (G.obj x))
  natural {x _} p t :=
    (congrArg ((E.backward α).app x) (Q.natural (G.map p) t)).trans
      ((E.backward α).natural p _)

theorem identify_inverse (left : ∀ z v, Q.app z (P.app z v) = v)
    (right : ∀ z v, P.app z (Q.app z v) = v) :
    (∀ x v, (E.unidentify α Q).app x ((E.identify α P).app x v) = v) ∧
    (∀ x v, (E.identify α P).app x ((E.unidentify α Q).app x v) = v) := by
  constructor
  · intro x v
    exact (congrArg ((E.backward α).app x) (left (G.obj x) ((E.forward α).app x v))).trans
      (E.backward_forward α x v)
  · intro x v
    exact (congrArg (P.app (G.obj x)) (E.forward_backward α x (Q.app (G.obj x) v))).trans
      (right (G.obj x) v)

end LeanK6.Divisibility.Orbifold.LocalSystem

namespace LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack.Points
open Orbifold

variable {A D D₁ Z : PositiveFormStack.{u,v}} (f : Map A D Z) (g : Map A D₁ Z)
    (E : System Z) (ss : E.Semisimple) (a : E.H)
    {d d' : D.points} (γ : D.stack.Path d d') {e : D₁.points}
    {σ : Z.stack.ComplexOrb ⥤ Z.stack.ComplexOrb} (α : atPoint f d' ⟶ atPoint g e ⋙ σ)
    (P : (E.pull σ).Flat E) (hP : P.pushH (E.pullH σ a) = a)
    (Q : E.Flat (E.pull σ)) (left : ∀ z v, Q.app z (P.app z v) = v)
    (right : ∀ z v, P.app z (Q.app z v) = v)

include hP left right

theorem identify_iso :
    (∃ J : (E.pull (atPoint g e)).Flat (E.pull (atPoint f d')),
      (∀ x v, J.app x ((E.identify α P).app x v) = v) ∧
      (∀ x v, (E.identify α P).app x (J.app x v) = v)) ∧
    ∃ T : (E.pull (atPoint f d)).Flat (E.pull (atPoint g e)),
      (∀ x v, T.app x v = (E.identify α P).app x ((parallel f E γ).app x v)) ∧
      (∃ U : (E.pull (atPoint g e)).Flat (E.pull (atPoint f d)),
        (∀ x v, U.app x (T.app x v) = v) ∧ (∀ x v, T.app x (U.app x v) = v)) ∧
      T.pushH (E.pullH (atPoint f d) a) = E.pullH (atPoint g e) a ∧
      pullback g E (harmonic E ss a) e = applyFlat T (pullback f E (harmonic E ss a) d) := by
  obtain ⟨l,r⟩ := E.identify_inverse α P Q left right
  obtain ⟨V,lv,rv⟩ := flat_iso f E γ
  refine ⟨⟨E.unidentify α Q,l,r⟩,(E.identify α P).comp (parallel f E γ),fun _ _ => rfl,
    ⟨V.comp (E.unidentify α Q),?_,?_⟩,?_,identify f g E ss a γ α P hP⟩
  · exact fun x v => (congrArg (V.app x) (l x ((parallel f E γ).app x v))).trans (lv x v)
  · exact fun x v => (congrArg ((E.identify α P).app x) (rv x ((E.unidentify α Q).app x v))).trans
      (r x v)
  · rw [LocalSystem.Flat.comp_pushH,prism f E γ a,E.identify_class α P a hP]

end LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack.Points
end
