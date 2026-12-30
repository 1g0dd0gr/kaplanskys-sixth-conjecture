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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Cover
public import LeanK6.Moduli.Stacks.Properness.CoordinateRing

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

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
  [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M]

namespace Family

theorem along_chain (F : Family X S) (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M)
    (x : S.Pt K) (y : S.Pt L) (z : S.Pt M)
    (h : push φ x = y) (k : push ψ y = z) (e : push (ψ.comp φ) x = z) :
    F.along (ψ.comp φ) x z e = (X.chain φ ψ).app (F.obj x) ≫
      (X.pull ψ).map (F.along φ x y h) ≫ F.along ψ y z k := by
  subst h k
  exact (F.along_refl _ _).trans ((F.chain φ ψ x).trans (by
    rw [F.along_refl,F.along_refl]))

def alongMap (F : Family X S) (p : Regular W S) (φ : K →ₐ[ℂ] L)
    (x : W.Pt K) (y : W.Pt L) (h : push φ x = y) :
    (X.pull φ).obj (F.obj (p.app x)) ⟶ F.obj (p.app y) :=
  F.along φ _ _ ((p.push_app φ x).trans (congrArg p.app h))

theorem alongMap_chain (F : Family X S) (p : Regular W S)
    (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M)
    (x : W.Pt K) (y : W.Pt L) (z : W.Pt M)
    (h : push φ x = y) (k : push ψ y = z) (e : push (ψ.comp φ) x = z) :
    F.alongMap p (ψ.comp φ) x z e = (X.chain φ ψ).app (F.obj (p.app x)) ≫
      (X.pull ψ).map (F.alongMap p φ x y h) ≫ F.alongMap p ψ y z k :=
  F.along_chain _ _ _ _ _ _ _ _

end Family

namespace Lift

variable {a : Family X U} {b : Family X S} {p : Regular W S} {z : Regular W U}

abbrev ArrowAt (a : Family X U) (b : Family X S) (p : Regular W S) (z : Regular W U) :=
  a.obj (z.app W.universal) ⟶ b.obj (p.app W.universal)

variable (r : ArrowAt a b p z)

def specialize (φ : W.Coord →ₐ[ℂ] K) (w : W.Pt K) (hw : push φ W.universal = w) :
    a.obj (z.app w) ⟶ b.obj (p.app w) :=
  Groupoid.inv (a.alongMap z φ W.universal w hw) ≫ (X.pull φ).map r ≫
    b.alongMap p φ W.universal w hw

theorem specialize_natural (φ : W.Coord →ₐ[ℂ] K) (ψ : K →ₐ[ℂ] L)
    (w : W.Pt K) (hw : push φ W.universal = w)
    (θ : W.Coord →ₐ[ℂ] L) (e : ψ.comp φ = θ) (ht : push θ W.universal = push ψ w) :
    (X.pull ψ).map (specialize r φ w hw) ≫ b.alongMap p ψ w _ rfl =
      a.alongMap z ψ w _ rfl ≫ specialize r θ (push ψ w) ht := by
  subst θ
  unfold specialize
  rw [a.alongMap_chain z φ ψ _ w _ hw rfl ht,b.alongMap_chain p φ ψ _ w _ hw rfl ht]
  rw [(X.chain φ ψ).naturality_assoc r]
  simp only [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.map_comp,
    Groupoid.inv_eq_inv,CategoryTheory.Functor.map_inv,IsIso.inv_comp,Category.assoc,IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id_assoc]

def ofUniversal : Lift a b p z where
  app w := specialize r (evaluate w) w (push_evaluate w)
  natural ψ w := specialize_natural r (evaluate w) ψ w (push_evaluate w)
    (evaluate (push ψ w)) (comp_evaluate ψ w) (push_evaluate _)

theorem specialize_app (l : Lift a b p z) (φ : W.Coord →ₐ[ℂ] K) (w : W.Pt K)
    (hw : push φ W.universal = w) :
    specialize (l.app W.universal) φ w hw = l.app w := by
  subst w
  unfold specialize
  apply (cancel_epi (a.alongMap z φ W.universal _ rfl)).mp
  rw [Groupoid.inv_eq_inv,IsIso.hom_inv_id_assoc]
  exact l.natural φ W.universal

theorem evaluate_universal (W : Affine) :
    evaluate W.universal = AlgHom.id ℂ W.Coord :=
  coord_ext (push_evaluate W.universal)

theorem specialize_id (φ : W.Coord →ₐ[ℂ] W.Coord) (he : φ = AlgHom.id ℂ W.Coord)
    (hw : push φ W.universal = W.universal) : specialize r φ W.universal hw = r := by
  subst φ
  have hu {V : Affine} (f : Family X V) (g : Regular W V) :
      f.alongMap g (AlgHom.id ℂ W.Coord) W.universal W.universal hw =
        (X.unit W.Coord).app (f.obj (g.app W.universal)) :=
    (f.along_refl _ _).trans (f.unit _)
  unfold specialize
  rw [hu a z,hu b p,(X.unit W.Coord).naturality r,Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]
  rfl

theorem app_universal : (ofUniversal r).app W.universal = r :=
  specialize_id r _ (evaluate_universal W) _

theorem ofUniversal_app (l : Lift a b p z) : ofUniversal (l.app W.universal) = l := by
  have ext {f g : Lift a b p z}
      (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (w : W.Pt R), f.app w = g.app w) :
      f = g := by
    cases f
    cases g
    congr 1
    funext R _ _ w
    exact h R w
  exact ext fun _ _ _ w => specialize_app l (evaluate w) w (push_evaluate w)

def yoneda (a : Family X U) (b : Family X S) (p : Regular W S) (z : Regular W U) :
    Lift a b p z ≃ ArrowAt a b p z where
  toFun l := l.app W.universal
  invFun := ofUniversal
  left_inv := ofUniversal_app
  right_inv := app_universal

end Lift

end LeanK6.Divisibility.Algebraic.Fibered
end
