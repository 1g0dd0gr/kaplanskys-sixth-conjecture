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
public import LeanK6.Divisibility.DiagonalAction.ActionPairs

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
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E

open ProductCenter MonoidalOpposite
open CategoryTheory.Limits
local notation "F" => act b hb be hbe

local notation "O" => ordinary b hb be hbe
local notation "J" => ProductCenter.pairing K 𝓒 ⋙ O
local notation "P" => ProductCenter.Pair K 𝓒

def restrictDelta : 𝓔 ⥤ 𝓒 where
  obj R := ⟨R.V,(pull b hb be hbe R).comp (Bialgebra.comulAlgHom K H)⟩
  map {R S} f := RepCat.ofMat (RepCat.mat (X := R) (Y := S) f)
    (fun a => pull_maps b hb be hbe f (Coalgebra.comul a))
  map_id R := RepCat.hom_ext (by rw [RepCat.mat_ofMat,RepCat.mat_id,RepCat.mat_id])
  map_comp f g := RepCat.hom_ext (by rw [RepCat.mat_ofMat,RepCat.mat_comp,
    RepCat.mat_comp,RepCat.mat_ofMat,RepCat.mat_ofMat])

local notation "Δ" => restrictDelta b hb be hbe

theorem restrict_map {R S : 𝓔} (f : R ⟶ S) :
    RepCat.mat ((Δ).map f) = RepCat.mat f := rfl

instance : (Δ).Additive where
  map_add {_ _} {f g} := RepCat.hom_ext (by rw [restrict_map,RepCat.mat_add,RepCat.mat_add,
    restrict_map,restrict_map])

instance : (Δ).Linear K where
  map_smul f a := RepCat.hom_ext (by rw [restrict_map,RepCat.mat_smul,RepCat.mat_smul,restrict_map])

theorem restrict_outer (X : P) :
    ((Δ).obj ((O).obj X)).ρ = Rep.pair X.left.ρ X.right.ρ := by
  have eq : pull b hb be hbe ((O).obj X) = Rep.external X.left.ρ X.right.ρ := by
    apply AlgHom.toLinearMap_injective
    apply (b.tensorProduct b).ext
    rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,AlgHom.toLinearMap_apply,pull_basis]
    exact outer_basis b hb be hbe X i j
  change (pull b hb be hbe ((O).obj X)).comp (Bialgebra.comulAlgHom K H) = _
  rw [eq]
  rfl

def restrictPair (X : P) : (Δ).obj ((O).obj X) ≅ X.left ⊗ X.right := by
  refine RepCat.permIso (Equiv.refl _) ?_
  intro a
  rw [restrict_outer,RepCat.shift_refl,Matrix.mul_one,Matrix.one_mul]
  rfl

def restrictPairIso (X : P) :
    (Δ).obj ((O).obj X) ≅ (X.left ⊗ 𝟙_ 𝓒) ⊗ X.right :=
  restrictPair b hb be hbe X ≪≫ (tensorRight X.right).mapIso (ρ_ X.left).symm

theorem restrictPairIso_mat (X : P) :
    RepCat.mat (restrictPairIso b hb be hbe X).hom =
      Rep.shift K (Equiv.prodPUnit X.left.V).symm ⊗ₖ (1 : Matrix X.right.V X.right.V K) := by
  rw [restrictPairIso,Iso.trans_hom,RepCat.mat_comp]
  have h : RepCat.mat (restrictPair b hb be hbe X).hom =
      (1 : Matrix (X.left.V × X.right.V) (X.left.V × X.right.V) K) :=
    RepCat.shift_refl (X.left.V × X.right.V)
  rw [h]
  exact Matrix.mul_one _

theorem restricted_natural {X Y : P} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    (Δ).map ((O).map (f ⊗ₜ[K] g)) ≫ (restrictPairIso b hb be hbe Y).hom =
      (restrictPairIso b hb be hbe X).hom ≫ ((f ⊗ₘ 𝟙 (𝟙_ 𝓒)) ⊗ₘ g) := by
  apply RepCat.hom_ext
  rw [RepCat.mat_comp,RepCat.mat_comp,restrict_map,restrictPairIso_mat,restrictPairIso_mat]
  have eq : RepCat.mat ((O).map (f ⊗ₜ[K] g)) = RepCat.mat f ⊗ₖ RepCat.mat g :=
    outerMap_pure b hb be hbe (X := X) (Y := Y) f g
  have e : RepCat.mat ((f ⊗ₘ 𝟙 (𝟙_ 𝓒)) ⊗ₘ g) =
      (RepCat.mat f ⊗ₖ (1 : Matrix Unit Unit K)) ⊗ₖ RepCat.mat g := rfl
  rw [eq,e,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  congr 1
  ext ⟨i,⟨⟩⟩ j
  rw [Rep.shift_mul,Rep.mul_shift]
  change RepCat.mat f i j = RepCat.mat f i j * (1 : Matrix Unit Unit K) () ()
  rw [Matrix.one_apply_eq,mul_one]

def restrictedComparison :
    (J) ⋙ Δ ≅ externalActionFunctor (𝟙_ 𝓒) :=
  NatIso.ofComponents (fun X => restrictPairIso b hb be hbe ((ProductCenter.pairing K 𝓒).obj X))
    (fun {X X'} f => by
      have h := restricted_natural b hb be hbe (X := (ProductCenter.pairing K 𝓒).obj X)
        (Y := (ProductCenter.pairing K 𝓒).obj X') f.1 f.2.unmop
      rw [tensorHom_id] at h
      exact h)

end LeanK6.Divisibility.DiagonalAction
end
