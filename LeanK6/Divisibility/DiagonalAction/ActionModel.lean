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
public import LeanK6.Divisibility.DiagonalAction.ActionConvolution
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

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
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U]

local notation "L" => first b hb be hbe
local notation "D" => last b hb be hbe

def act (R : 𝓔) (X : 𝓒) : 𝓒 :=
  ⟨R.V × X.V,sandwich (L R) (D R) (commute b hb be hbe R) X.ρ⟩

local notation "F" => act b hb be hbe

theorem act_conv (R : 𝓔) (X : 𝓒) :
    (F R X).ρ.toLinearMap =
      conv (conv (onFst X.V (L R).toLinearMap) (onSnd R.V X.ρ.toLinearMap))
        (onFst X.V (D R).toLinearMap) :=
  sandwich_conv _ _ (commute b hb be hbe R) _

def arrowsAct {R S : 𝓔} {X Y : 𝓒} (f : R ⟶ S) (g : X ⟶ Y) :
    F R X ⟶ F S Y := by
  refine RepCat.ofMat (RepCat.mat f ⊗ₖ RepCat.mat g) ?_
  have h : Carries (L R).toLinearMap (L S).toLinearMap (RepCat.mat f) :=
    first_maps b hb be hbe f
  have q : Carries (D R).toLinearMap (D S).toLinearMap (RepCat.mat f) :=
    last_maps b hb be hbe f
  have k : Carries X.ρ.toLinearMap Y.ρ.toLinearMap (RepCat.mat g) := RepCat.maps g
  change Carries (F R X).ρ.toLinearMap (F S Y).ρ.toLinearMap (RepCat.mat f ⊗ₖ RepCat.mat g)
  rw [act_conv,act_conv]
  exact ((h.fst _).mul (k.snd _)).mul (q.fst _)

local notation "M" => arrowsAct b hb be hbe

theorem arrowsAct_mat {R S : 𝓔} {X Y : 𝓒} (f : R ⟶ S) (g : X ⟶ Y) :
    RepCat.mat (M f g) = RepCat.mat f ⊗ₖ RepCat.mat g := rfl

theorem assoc_first (P : Family K H V) :
    Carries (onFst U (onFst W P)) (onFst (W × U) P) (Rep.shift K (Equiv.prodAssoc V W U)) := by
  intro x
  rw [onFst_apply,onFst_apply,onFst_apply,← Matrix.one_kronecker_one (m := W) (n := U)]
  exact (RepCat.assoc_natural (P x) 1 1).symm

theorem assoc_middle (P : Family K H W) :
    Carries (onFst U (onSnd V P)) (onSnd V (onFst U P)) (Rep.shift K (Equiv.prodAssoc V W U)) := by
  intro x
  simp only [onFst_apply,onSnd_apply]
  exact (RepCat.assoc_natural 1 (P x) 1).symm

theorem assoc_last (P : Family K H U) :
    Carries (onSnd (V × W) P) (onSnd V (onSnd W P)) (Rep.shift K (Equiv.prodAssoc V W U)) := by
  intro x
  rw [onSnd_apply,onSnd_apply,onSnd_apply,← Matrix.one_kronecker_one (m := V) (n := W)]
  exact (RepCat.assoc_natural 1 1 (P x)).symm

def assocIso (he : read be = grid (read b) (cop (read b))) (R S : 𝓔) (X : 𝓒) : F (R ⊗ S) X ≅ F R (F S X) := by
  refine RepCat.permIso (Equiv.prodAssoc R.V S.V X.V) ?_
  have e := tensor_factors b hb be hbe he R S
  change Carries (F (R ⊗ S) X).ρ.toLinearMap (F R (F S X)).ρ.toLinearMap
    (Rep.shift K (Equiv.prodAssoc R.V S.V X.V))
  rw [act_conv,act_conv,e.1,e.2,pair_conv,reversePair_conv,act_conv,
    onFst_conv,onFst_conv,onSnd_conv,onSnd_conv]
  simp only [conv_assoc]
  exact (assoc_first _).mul ((assoc_middle _).mul
    ((assoc_last _).mul ((assoc_middle _).mul (assoc_first _))))

def unitIso (he : read be = grid (read b) (cop (read b))) (X : 𝓒) : F (𝟙_ 𝓔) X ≅ X := by
  refine RepCat.permIso (Equiv.punitProd X.V) ?_
  have e := unit_factors b hb be hbe he
  change Carries (F (𝟙_ 𝓔) X).ρ.toLinearMap X.ρ.toLinearMap (Rep.shift K (Equiv.punitProd X.V))
  rw [act_conv,e.1,e.2,unit_conv,onFst_unit,convUnit_left,convUnit_right]
  intro x
  exact (RepCat.left_natural (X.ρ x)).symm

@[instance_reducible]
def action (he : read be = grid (read b) (cop (read b))) : MonoidalLeftAction 𝓔 𝓒 where
  actionObj := F
  actionHomLeft f X := M f (𝟙 X)
  actionHomRight R {_ _} g := M (𝟙 R) g
  actionHom f g := M f g
  actionAssocIso := assocIso b hb be hbe he
  actionUnitIso := unitIso b hb be hbe he
  actionHom_def {R S X Y} f g := RepCat.hom_ext (by
    change RepCat.mat f ⊗ₖ RepCat.mat g =
      ((1 : Matrix S.V S.V K) ⊗ₖ RepCat.mat g) * (RepCat.mat f ⊗ₖ (1 : Matrix X.V X.V K))
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one])
  actionHomRight_id _ _ := RepCat.hom_ext Matrix.one_kronecker_one
  id_actionHomLeft _ _ := RepCat.hom_ext Matrix.one_kronecker_one
  actionHom_comp f g h k := RepCat.hom_ext
    (Matrix.mul_kronecker_mul (RepCat.mat g) (RepCat.mat f) (RepCat.mat k) (RepCat.mat h))
  actionAssocIso_hom_naturality f g h := RepCat.hom_ext
    (RepCat.assoc_natural (RepCat.mat f) (RepCat.mat g) (RepCat.mat h))
  actionUnitIso_hom_naturality f := RepCat.hom_ext (RepCat.left_natural (RepCat.mat f)).symm
  whiskerLeft_actionHomLeft R {S T'} f X := RepCat.hom_ext (by
    change ((1 : Matrix R.V R.V K) ⊗ₖ RepCat.mat f) ⊗ₖ (1 : Matrix X.V X.V K) =
      Rep.shift K (Equiv.prodAssoc R.V T'.V X.V).symm *
        ((1 : Matrix R.V R.V K) ⊗ₖ (RepCat.mat f ⊗ₖ (1 : Matrix X.V X.V K))) *
          Rep.shift K (Equiv.prodAssoc R.V S.V X.V)
    rw [Matrix.mul_assoc,← RepCat.assoc_natural,← Matrix.mul_assoc,Rep.shift_shift,Matrix.one_mul])
  whiskerRight_actionHomLeft {R S} T' f X := RepCat.hom_ext (by
    change (RepCat.mat f ⊗ₖ (1 : Matrix T'.V T'.V K)) ⊗ₖ (1 : Matrix X.V X.V K) =
      Rep.shift K (Equiv.prodAssoc S.V T'.V X.V).symm *
        (RepCat.mat f ⊗ₖ (1 : Matrix (T'.V × X.V) (T'.V × X.V) K)) *
          Rep.shift K (Equiv.prodAssoc R.V T'.V X.V)
    rw [Matrix.mul_assoc,← Matrix.one_kronecker_one (m := T'.V) (n := X.V),
      ← RepCat.assoc_natural,← Matrix.mul_assoc,Rep.shift_shift,Matrix.one_mul])
  associator_actionHom R S T' X := RepCat.hom_ext (by
    change ((1 : Matrix R.V R.V K) ⊗ₖ Rep.shift K (Equiv.prodAssoc S.V T'.V X.V)) *
      Rep.shift K (Equiv.prodAssoc R.V (S.V × T'.V) X.V) *
        (Rep.shift K (Equiv.prodAssoc R.V S.V T'.V) ⊗ₖ (1 : Matrix X.V X.V K)) =
      Rep.shift K (Equiv.prodAssoc R.V S.V (T'.V × X.V)) *
        Rep.shift K (Equiv.prodAssoc (R.V × S.V) T'.V X.V)
    rw [← RepCat.shift_refl,← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_kron,
      RepCat.shift_mul_shift,RepCat.shift_mul_shift,RepCat.shift_mul_shift]
    rfl)
  leftUnitor_actionHom R X := RepCat.hom_ext (by
    change Rep.shift K (Equiv.punitProd R.V) ⊗ₖ (1 : Matrix X.V X.V K) =
      Rep.shift K (Equiv.punitProd (R.V × X.V)) * Rep.shift K (Equiv.prodAssoc Unit R.V X.V)
    rw [← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
    rfl)
  rightUnitor_actionHom R X := RepCat.hom_ext (by
    change Rep.shift K (Equiv.prodPUnit R.V) ⊗ₖ (1 : Matrix X.V X.V K) =
      ((1 : Matrix R.V R.V K) ⊗ₖ Rep.shift K (Equiv.punitProd X.V)) *
        Rep.shift K (Equiv.prodAssoc R.V Unit X.V)
    rw [← RepCat.shift_refl,← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_kron,
      RepCat.shift_mul_shift]
    rfl)

end LeanK6.Divisibility.DiagonalAction
end
