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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.UniversalLifts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {S U W : Affine}

structure Space.Coherent (X : Space.{u,v}) : Prop where
  unitLeft : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (f : K →ₐ[ℂ] L) (x : X.fiber K),
    (X.chain (AlgHom.id ℂ K) f).app x ≫ (X.pull f).map ((X.unit K).app x) =
      𝟙 ((X.pull f).obj x)
  unitRight : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (f : K →ₐ[ℂ] L) (x : X.fiber K),
    (X.chain f (AlgHom.id ℂ L)).app x ≫ (X.unit L).app ((X.pull f).obj x) =
      𝟙 ((X.pull f).obj x)
  assoc : ∀ {K L M N : Type} [CommRing K] [CommRing L] [CommRing M] [CommRing N]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] [Algebra ℂ N]
    (f : K →ₐ[ℂ] L) (φ : L →ₐ[ℂ] M) (ψ : M →ₐ[ℂ] N) (x : X.fiber K),
    (X.chain f (ψ.comp φ)).app x ≫ (X.chain φ ψ).app ((X.pull f).obj x) =
    (X.chain (φ.comp f) ψ).app x ≫ (X.pull ψ).map ((X.chain f φ).app x)

namespace RepresentableFamilies

variable {K L M N : Type} [CommRing K] [CommRing L] [CommRing M] [CommRing N]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] [Algebra ℂ N]

def transition (x : X.fiber K) (f : K →ₐ[ℂ] L) (φ : L →ₐ[ℂ] M) (g : K →ₐ[ℂ] M)
    (e : φ.comp f = g) :
    (X.pull φ).obj ((X.pull f).obj x) ⟶ (X.pull g).obj x :=
  Groupoid.inv ((X.chain f φ).app x) ≫ eqToHom (congrArg (fun k => (X.pull k).obj x) e)

theorem transition_refl (x : X.fiber K) (f : K →ₐ[ℂ] L) (φ : L →ₐ[ℂ] M) :
    transition x f φ (φ.comp f) rfl = Groupoid.inv ((X.chain f φ).app x) :=
  Category.comp_id _

theorem transition_unit (h : X.Coherent) (x : X.fiber K) (f : K →ₐ[ℂ] L)
    (e : (AlgHom.id ℂ L).comp f = f) :
    transition x f (AlgHom.id ℂ L) f e = (X.unit L).app ((X.pull f).obj x) := by
  refine (transition_refl x f (AlgHom.id ℂ L)).trans ?_
  apply (cancel_epi ((X.chain f (AlgHom.id ℂ L)).app x)).mp
  exact (Groupoid.comp_inv _).trans (h.unitRight f x).symm

theorem transition_comp (h : X.Coherent) (x : X.fiber K)
    (f : K →ₐ[ℂ] L) (φ : L →ₐ[ℂ] M) (ψ : M →ₐ[ℂ] N)
    (g : K →ₐ[ℂ] M) (k : K →ₐ[ℂ] N) (e : φ.comp f = g)
    (d : ψ.comp g = k) (c : (ψ.comp φ).comp f = k) :
    transition x f (ψ.comp φ) k c = (X.chain φ ψ).app ((X.pull f).obj x) ≫
      (X.pull ψ).map (transition x f φ g e) ≫ transition x g ψ k d := by
  subst e d
  refine (transition_refl x f (ψ.comp φ)).trans ?_
  rw [transition_refl,transition_refl]
  apply (cancel_epi ((X.chain f (ψ.comp φ)).app x)).mp
  rw [Groupoid.comp_inv,← Category.assoc,h.assoc]
  simp only [Category.assoc,Groupoid.inv_eq_inv,CategoryTheory.Functor.map_inv,
    IsIso.hom_inv_id_assoc,IsIso.hom_inv_id]

def family (h : X.Coherent) (x : X.fiber S.Coord) : Family X S where
  obj w := (X.pull (evaluate w)).obj x
  base φ w := transition x (evaluate w) φ _ (comp_evaluate φ w)
  unit w := transition_unit h x (evaluate w) (comp_evaluate _ w)
  chain φ ψ w := transition_comp h x (evaluate w) φ ψ _ _
    (comp_evaluate φ w) (comp_evaluate ψ (push φ w)) (comp_evaluate (ψ.comp φ) w)

def atUniversal (h : X.Coherent) (x : X.fiber S.Coord) :
    (family h x).obj S.universal ⟶ x :=
  eqToHom (congrArg (fun f => (X.pull f).obj x) (Lift.evaluate_universal S)) ≫
    (X.unit S.Coord).app x

def compare (h : X.Coherent) (b : Family X S) (w : S.Pt K) :
    (family h (b.obj S.universal)).obj w ⟶ b.obj w :=
  b.along (evaluate w) _ _ (push_evaluate w)

theorem compare_natural (h : X.Coherent) (b : Family X S)
    (φ : K →ₐ[ℂ] L) (w : S.Pt K) :
    (X.pull φ).map (compare h b w) ≫ b.base φ w =
      (family h (b.obj S.universal)).base φ w ≫ compare h b (push φ w) := by
  have aux (g : S.Coord →ₐ[ℂ] L) (e : φ.comp (evaluate w) = g)
      (k : push g S.universal = push φ w) :
      (X.pull φ).map (compare h b w) ≫ b.base φ w =
        transition (b.obj S.universal) (evaluate w) φ g e ≫ b.along g _ _ k := by
    subst g
    rw [transition_refl,b.along_chain (evaluate w) φ _ w _ (push_evaluate w) rfl k,
      Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc,b.along_refl]
    rfl
  exact aux _ (comp_evaluate φ w) (push_evaluate (push φ w))

end RepresentableFamilies

end LeanK6.Divisibility.Algebraic.Fibered
end
