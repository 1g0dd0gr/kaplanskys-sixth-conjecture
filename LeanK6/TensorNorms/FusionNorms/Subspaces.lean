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
public import LeanK6.TensorNorms.FusionNorms.Rep
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanK6.Statements.Fusion.RepCat
open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix Module
open LeanK6.IntegralTensors.RegularMeridian
open scoped Kronecker

variable {L H : Type} [Field L] [Ring H] [HopfAlgebra L H]
    {P B X Y : RepCat L H}

abbrev Vectors (X : RepCat L H) := X.V → L
def act (X : RepCat L H) : H →ₐ[L] Module.End L X.Vectors :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp X.ρ

theorem act_apply (a : H) (x : X.Vectors) : X.act a x = X.ρ a *ᵥ x := rfl

theorem mat_natural (f : X ⟶ Y) (a : H) (x : X.Vectors) :
    Y.act a (mat f *ᵥ x) = mat f *ᵥ X.act a x := by
  rw [act_apply,act_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,maps f a]

theorem vec_ext {f g : X ⟶ Y} (h : ∀ x, mat f *ᵥ x = mat g *ᵥ x) : f = g :=
  hom_ext (Matrix.ext_of_mulVec_single fun _ => h _)

def ofLinear (f : X.Vectors →ₗ[L] Y.Vectors)
    (hf : ∀ a x, Y.act a (f x) = f (X.act a x)) : X ⟶ Y :=
  ofMat (LinearMap.toMatrix' f) (by
    intro a
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact hf _ _)

theorem ofLinear_apply (f : X.Vectors →ₗ[L] Y.Vectors)
    (hf : ∀ a x, Y.act a (f x) = f (X.act a x)) (x : X.Vectors) :
    mat (ofLinear f hf) *ᵥ x = f x :=
  LinearMap.toMatrix'_mulVec f x

theorem nonzero_iff (X : RepCat L H) : ¬ IsZero X ↔ Nonempty X.V := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    by_contra hn
    apply h
    apply hom_ext
    ext i
    exact (hn ⟨i⟩).elim
  rintro ⟨i⟩ e
  have h := congrFun (congrFun (congrArg mat e) i) i
  simp only [mat_id,mat_zero,Matrix.one_apply_eq,Matrix.zero_apply,one_ne_zero] at h

section Model
variable {M : Type} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    (ρ : H →ₐ[L] Module.End L M)

def present : RepCat L H :=
  ⟨Fin (finrank L M),(LinearMap.toMatrixAlgEquiv (Module.finBasis L M)).toAlgHom.comp ρ⟩

def coord : M ≃ₗ[L] (present ρ).Vectors := (Module.finBasis L M).equivFun

theorem act_coord (a : H) (x : M) :
    (present ρ).act a (coord ρ x) = coord ρ (ρ a x) :=
  LinearMap.toMatrix_mulVec_repr (Module.finBasis L M) (Module.finBasis L M) (ρ a) x

theorem coord_symm_act (a : H) (x : (present ρ).Vectors) :
    (coord ρ).symm ((present ρ).act a x) = ρ a ((coord ρ).symm x) := by
  apply (coord ρ).injective
  rw [LinearEquiv.apply_symm_apply,← act_coord,LinearEquiv.apply_symm_apply]

end Model

structure Stable (X : RepCat L H) where
  space : Submodule L X.Vectors
  closed : ∀ a, ∀ x ∈ space, X.act a x ∈ space

namespace Stable
variable (U : Stable X)

def restriction : H →ₐ[L] Module.End L U.space :=
  AlgHom.ofLinearMap
    { toFun a := (X.act a).restrict (U.closed a)
      map_add' := by
        intro a b
        exact LinearMap.ext fun x => Subtype.ext (by
          change X.act (a + b) x.val = X.act a x.val + X.act b x.val
          rw [map_add, LinearMap.add_apply])
      map_smul' := by
        intro c a
        exact LinearMap.ext fun x => Subtype.ext (by
          change X.act (c • a) x.val = c • X.act a x.val
          rw [map_smul, LinearMap.smul_apply]) }
    (LinearMap.ext fun x => Subtype.ext (by change X.act 1 x.val = x.val; rw [map_one]; rfl))
    (fun a b => LinearMap.ext fun x => Subtype.ext (by
      change X.act (a * b) x.val = X.act a (X.act b x.val)
      rw [map_mul]; rfl))

def obj : RepCat L H := present U.restriction
def basis : U.space ≃ₗ[L] U.obj.Vectors := coord U.restriction

def ι : U.obj ⟶ X :=
  ofLinear (U.space.subtype.comp U.basis.symm.toLinearMap)
    (fun a x => congrArg Subtype.val (coord_symm_act U.restriction a x).symm)

theorem inclusion (x : U.obj.Vectors) : mat U.ι *ᵥ x = (U.basis.symm x).val := by
  rw [ι, ofLinear_apply]; rfl

theorem inclusion_range : LinearMap.range (mat U.ι).mulVecLin = U.space := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rw [Matrix.mulVecLin_apply,U.inclusion]
    exact (U.basis.symm x).property
  intro hz
  exact ⟨U.basis ⟨z,hz⟩,(U.inclusion _).trans (congrArg Subtype.val (U.basis.symm_apply_apply _))⟩

instance inclusion_mono : Mono U.ι where
  right_cancellation {Z} f g e := by
    apply vec_ext
    intro x
    have h := congrArg (fun k : Z ⟶ X => mat k *ᵥ x) e
    simp only [mat_comp, ← Matrix.mulVec_mulVec,U.inclusion] at h
    exact U.basis.symm.injective (Subtype.ext h)

def induced (t : Y ⟶ X) (ht : ∀ y, mat t *ᵥ y ∈ U.space) : Y ⟶ U.obj :=
  ofLinear (U.basis.toLinearMap.comp ((mat t).mulVecLin.codRestrict U.space ht)) (by
    intro a y
    change (present U.restriction).act a (coord U.restriction ⟨mat t *ᵥ y,ht y⟩) =
      coord U.restriction ⟨mat t *ᵥ Y.act a y, ht _⟩
    rw [act_coord]
    exact congrArg (coord U.restriction) (Subtype.ext (mat_natural t a y)))

theorem induced_apply (t : Y ⟶ X) (ht : ∀ y, mat t *ᵥ y ∈ U.space) (y : Y.Vectors) :
    mat (U.induced t ht) *ᵥ y = U.basis ⟨mat t *ᵥ y, ht y⟩ := by
  rw [induced,ofLinear_apply]; rfl

theorem induced_ι (t : Y ⟶ X) (ht : ∀ y, mat t *ᵥ y ∈ U.space) :
    U.induced t ht ≫ U.ι = t := by
  apply vec_ext
  intro y
  rw [mat_comp,← Matrix.mulVec_mulVec,U.inclusion,U.induced_apply,LinearEquiv.symm_apply_apply]

end Stable

def image (f : X ⟶ Y) : Stable Y where
  space := LinearMap.range (mat f).mulVecLin
  closed := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨X.act a x,(mat_natural f a x).symm⟩

def kernel (f : X ⟶ Y) : Stable X where
  space := LinearMap.ker (mat f).mulVecLin
  closed := by
    intro a x hx
    change mat f *ᵥ x = 0 at hx
    change mat f *ᵥ X.act a x = 0
    rw [← mat_natural, hx, map_zero]

theorem kernel_zero (f : X ⟶ Y) : (kernel f).ι ≫ f = 0 := by
  apply vec_ext
  intro z
  rw [mat_comp,← Matrix.mulVec_mulVec,Stable.inclusion,mat_zero,Matrix.zero_mulVec]
  exact ((kernel f).basis.symm z).property

theorem kernel_universal (f : X ⟶ Y) (g : P ⟶ X) (h : g ≫ f = 0) :
    ∃! u : P ⟶ (kernel f).obj, u ≫ (kernel f).ι = g := by
  have hg (x : P.Vectors) : mat g *ᵥ x ∈ (kernel f).space := by
    change mat f *ᵥ (mat g *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec,← mat_comp,h,mat_zero,Matrix.zero_mulVec]
  refine ⟨(kernel f).induced g hg,(kernel f).induced_ι _ _,fun u hu => ?_⟩
  exact (cancel_mono (kernel f).ι).mp (hu.trans ((kernel f).induced_ι g hg).symm)

end LeanK6.Statements.Fusion.RepCat
end
