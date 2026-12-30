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
public import LeanK6.Divisibility.DiagonalAction.ActionForm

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
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe

variable (X : RepCat K H) {Z : RepCat K H}

local notation "A" => fixed b hb be hbe he
local notation "J" => externalIso b hb be hbe
local notation "O" => outerMap b hb be hbe ProductCenter.Pair.one (inputPair X)
local notation "ε" => externalUnit b hb hs be hbe he

theorem contract_unit (f : 𝟙_ 𝓒 ⟶ dualRep X) (g : 𝟙_ 𝓒 ⟶ X) (k : Z ⟶ 𝟙_ 𝓒) :
    ((f ⊗ₘ 𝟙 Z) ⊗ₘ g) ≫ contract X k =
      (∑ x : X.V, RepCat.mat f x () * RepCat.mat g x ()) •
        ((λ_ Z).hom ▷ (𝟙_ 𝓒) ≫ (ρ_ Z).hom ≫ k) := by
  apply RepCat.hom_ext
  ext ⟨⟩ ⟨⟨⟨⟩,z⟩,⟨⟩⟩
  simp only [RepCat.mat_comp,RepCat.mat_tensor,RepCat.mat_id,RepCat.mat_smul,
    RepCat.mat_whiskerRight,RepCat.mat_left,RepCat.mat_right,
    ← RepCat.shift_refl,RepCat.shift_kron,Matrix.smul_apply,smul_eq_mul,Rep.mul_shift]
  rw [Matrix.mul_apply]
  change ∑ i : (X.V × Z.V) × X.V, RepCat.mat (contract X k) () i *
    ((RepCat.mat f ⊗ₖ (1 : Matrix Z.V Z.V K)) ⊗ₖ RepCat.mat g) i (((),z),()) =
    (∑ x : X.V, RepCat.mat f x () * RepCat.mat g x ()) * RepCat.mat k () z
  simp [Fintype.sum_prod_type,Matrix.one_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x,contract_entry,Matrix.one_apply_eq,mul_one]
  · ac_rfl
  · intro y _ hy
    rw [contract_entry,Matrix.one_apply_ne hy.symm]
    simp
  · simp

def fromUnit (f : 𝟙_ 𝓒 ⟶ dualRep X) (g : 𝟙_ 𝓒 ⟶ X) : 𝟙_ 𝓔 ⟶ X₀ X :=
  (ε).hom ≫ (O) (f ⊗ₜ[K] g)

theorem fromUnit_entry (f : 𝟙_ 𝓒 ⟶ dualRep X) (g : 𝟙_ 𝓒 ⟶ X) (x y : X.V) :
    RepCat.mat (fromUnit b hb hs be hbe he X f g) (x,y) () =
      RepCat.mat f x () * RepCat.mat g y () := by
  rw [fromUnit,RepCat.mat_comp,outerMap_pure,externalUnit_mat,Rep.mul_shift]
  rfl

theorem wrap_pure (f : 𝟙_ 𝓒 ⟶ dualRep X) (g : 𝟙_ 𝓒 ⟶ X) (k : Z ⟶ 𝟙_ 𝓒) :
    (A Z).map (fromUnit b hb hs be hbe he X f g) ≫ wrap b hb be hbe X k =
      (∑ x : X.V, RepCat.mat (fromUnit b hb hs be hbe he X f g) (x,x) ()) •
      ((unitIso b hb be hbe he Z).hom ≫ k) := by
  have n : (A Z).map ((O) (f ⊗ₜ[K] g)) ≫ (J (inputPair X) Z).hom =
      (J ProductCenter.Pair.one Z).hom ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ g) :=
    external_natural b hb be hbe (X := ProductCenter.Pair.one) (X' := inputPair X) f g (𝟙 Z)
  simp_rw [fromUnit_entry]
  rw [fromUnit,Functor.map_comp,Category.assoc,wrap,← Category.assoc ((A Z).map ((O) _)),
    n,Category.assoc,contract_unit,Linear.comp_smul,Linear.comp_smul,
    ← external_unit b hb hs be hbe he]
  simp only [Category.assoc]

include hs in
theorem wrap_unit (t : 𝟙_ 𝓔 ⟶ X₀ X) (k : Z ⟶ 𝟙_ 𝓒) :
    (A Z).map t ≫ wrap b hb be hbe X k =
      (∑ x : X.V, RepCat.mat t (x,x) ()) • ((unitIso b hb be hbe he Z).hom ≫ k) := by
  obtain ⟨a,rfl⟩ : ∃ u, t = (ε).hom ≫ (O) u := by
    refine ⟨(O).symm ((ε).inv ≫ t),?_⟩
    rw [LinearEquiv.apply_symm_apply,Iso.hom_inv_id_assoc]
  induction a using TensorProduct.inductionOn with
  | tmul f g => exact wrap_pure b hb hs be hbe he X f g k
  | add u v hu hv =>
    rw [map_add,Preadditive.comp_add,Functor.map_add,Preadditive.add_comp,hu,hv,RepCat.mat_add]
    simp only [Matrix.add_apply,Finset.sum_add_distrib,add_smul]

end LeanK6.Divisibility.DiagonalAction
end
