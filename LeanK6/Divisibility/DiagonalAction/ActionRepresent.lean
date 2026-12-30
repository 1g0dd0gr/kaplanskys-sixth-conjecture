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
public import LeanK6.Divisibility.DiagonalAction.ActionDiagonal

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 110000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
variable {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]

open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe
local notation "e₀" => sumBasis b hb hs be hbe
local notation "F" => act b hb be hbe
local notation "U₀" => fixed b hb be hbe he (𝟙_ 𝓒)
local notation "k₀" => Basis.singleton Unit K

variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

namespace Models
variable {b hb be hbe}
variable {R : RepCat K E}
variable {e : Basis R.V K X} {A B : H →ₐ[K] Module.End K X}
variable (h : Models b hb be hbe R e (fun a c => (A a).comp (B c)))

def repEquiv (ab : ∀ a c, Commute (A a) (B c)) :
    (R ⟶ B₀) ≃ₗ[K] (F R (𝟙_ 𝓒) ⟶ 𝟙_ 𝓒) :=
  (h.sumEquiv hs).trans ((generalBetaEquiv b hb hs e A B ab).trans (h.oneEquiv he).symm)

theorem repEquiv_value (ab : ∀ a c, Commute (A a) (B c)) (f : R ⟶ B₀) :
    Matrix.toLin (withUnit e) k₀ (RepCat.mat (h.repEquiv hs he ab f)) =
      (litBeta K d).comp (Matrix.toLin e e₀ (RepCat.mat f)) := by
  rw [← h.oneEquiv_apply he,repEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,generalBetaEquiv_apply,beta_sum b hb hs,h.sumEquiv_apply]
end Models

def repAt {R : 𝓔} (e : Basis R.V K X) : (R ⟶ B₀) ≃ₗ[K] (F R (𝟙_ 𝓒) ⟶ 𝟙_ 𝓒) :=
  (chart_models b hb be hbe R e).repEquiv hs he (chart_comm b hb be hbe R e)

theorem repAt_value {R : 𝓔} (e : Basis R.V K X) (f : R ⟶ B₀) :
    Matrix.toLin (withUnit e) k₀ (RepCat.mat (repAt b hb hs be hbe he e f)) =
      (litBeta K d).comp (Matrix.toLin e e₀ (RepCat.mat f)) :=
  (chart_models b hb be hbe R e).repEquiv_value hs he (chart_comm b hb be hbe R e) f

def diagonalBeta : (U₀).obj (B₀) ⟶ 𝟙_ 𝓒 :=
  repAt b hb hs be hbe he (R := B₀) (X := diagSum K d) e₀ (𝟙 _)

theorem beta_sum_value :
    Matrix.toLin (withUnit (X := diagSum K d) e₀) k₀ (RepCat.mat (diagonalBeta b hb hs be hbe he)) = litBeta K d := by
  have u := repAt_value b hb hs be hbe he (R := B₀) (X := diagSum K d) e₀ (𝟙 _)
  rw [RepCat.mat_id,← LinearMap.toMatrix_id e₀,Matrix.toLin_toMatrix,LinearMap.comp_id] at u
  exact u
 
theorem beta_right_evaluation (i : Fin n) (v : J K d i) (η : Dual K (J K d i)) :
    Matrix.toLin (withUnit (X := diagSum K d) e₀) k₀ (RepCat.mat (diagonalBeta b hb hs be hbe he))
      (inclTerm K d i (v ⊗ₜ[K] η)) = η v := by
  rw [beta_sum_value]
  exact LinearMap.congr_fun (beta_on_incl (K := K) (d := d) i) (v ⊗ₜ[K] η)

omit [DecidableEq W] in
theorem withUnit_toLin (e : Basis V K X) (q : Basis W K Y) (f : Matrix W V K) :
    Matrix.toLin (withUnit e) (withUnit q) (f ⊗ₖ (1 : Matrix Unit Unit K)) =
      Matrix.toLin e q f := by
  apply (LinearMap.toMatrix (withUnit e) (withUnit q)).injective
  rw [LinearMap.toMatrix_toLin]
  conv_lhs => lhs; rw [← LinearMap.toMatrix_toLin e q f]
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp only [withUnit,LinearMap.toMatrix_apply,Basis.reindex_apply,Basis.repr_reindex_apply,
    Matrix.kronecker_apply,Matrix.one_apply,ite_true,mul_one]
  rfl

namespace Models
variable {b hb be hbe}
variable {R : RepCat K E}
variable {e : Basis R.V K X} {A B : H →ₐ[K] Module.End K X}
variable (h : Models b hb be hbe R e (fun a c => (A a).comp (B c)))

theorem repEquiv_apply (ab : ∀ a c, Commute (A a) (B c)) (f : R ⟶ B₀) :
    h.repEquiv hs he ab f = (U₀).map f ≫ diagonalBeta b hb hs be hbe he := by
  apply RepCat.hom_ext
  apply (Matrix.toLin (withUnit e) k₀).injective
  rw [h.repEquiv_value,RepCat.mat_comp,Matrix.toLin_mul (withUnit e) (withUnit (X := diagSum K d) e₀) k₀,
    beta_sum_value,fixed_map]
  have aux := withUnit_toLin (V := R.V) (W := (B₀).V) (X := X) (Y := diagSum K d)
    e e₀ (RepCat.mat f)
  exact congrArg (fun a : X →ₗ[K] diagSum K d => (litBeta K d).comp a) aux.symm
end Models

def represent (R : 𝓔) : (R ⟶ B₀) ≃ₗ[K] ((U₀).obj R ⟶ 𝟙_ 𝓒) :=
  (chart_models b hb be hbe R (Pi.basisFun K R.V)).repEquiv hs he
    (chart_comm b hb be hbe R _)

theorem represent_apply {R : 𝓔} (g : R ⟶ B₀) :
    represent b hb hs be hbe he R g = (U₀).map g ≫ diagonalBeta b hb hs be hbe he :=
  (chart_models b hb be hbe R (Pi.basisFun K R.V)).repEquiv_apply hs he
    (chart_comm b hb be hbe R _) g

theorem represent_natural {R S : 𝓔} (f : S ⟶ R) (g : R ⟶ B₀) :
    represent b hb hs be hbe he S (f ≫ g) =
      (U₀).map f ≫ represent b hb hs be hbe he R g := by
  rw [represent_apply,represent_apply,Functor.map_comp,Category.assoc]

end LeanK6.Divisibility.DiagonalAction
end
