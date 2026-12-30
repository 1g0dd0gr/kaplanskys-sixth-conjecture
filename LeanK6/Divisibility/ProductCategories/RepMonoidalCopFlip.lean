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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCop

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Copposite
open MonoidalOpposite

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

local notation "𝒞" => RepCat K H
local notation "J" => hopf b hb hs
local notation "𝓓" => Reps b hb hs
local notation "F" => forward b hb hs
local notation "Q" => equiv b hb hs

instance forwardMonoidal : (F).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := unitIso b hb hs
    μIso := flip b hb hs
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    apply @RepCat.hom_ext K H _ _ (J)
    change Rep.shift K (Equiv.prodComm Y.unmop.V Z.unmop.V) *
        (RepCat.mat f.unmop ⊗ₖ (1 : Matrix Z.unmop.V Z.unmop.V K)) =
      ((1 : Matrix Z.unmop.V Z.unmop.V K) ⊗ₖ RepCat.mat f.unmop) *
        Rep.shift K (Equiv.prodComm X.unmop.V Z.unmop.V)
    ext ⟨z,y⟩ ⟨x,z'⟩
    rw [Rep.shift_mul, Rep.mul_shift]
    exact mul_comm _ _
  · intro X Y Z f
    apply @RepCat.hom_ext K H _ _ (J)
    change Rep.shift K (Equiv.prodComm Z.unmop.V Y.unmop.V) *
        ((1 : Matrix Z.unmop.V Z.unmop.V K) ⊗ₖ RepCat.mat f.unmop) =
      (RepCat.mat f.unmop ⊗ₖ (1 : Matrix Z.unmop.V Z.unmop.V K)) *
        Rep.shift K (Equiv.prodComm Z.unmop.V X.unmop.V)
    ext ⟨y,z⟩ ⟨z',x⟩
    rw [Rep.shift_mul, Rep.mul_shift]
    exact mul_comm _ _
  · intro X Y Z
    apply @RepCat.hom_ext K H _ _ (J)
    let A := X.unmop.V
    let B := Y.unmop.V
    let C := Z.unmop.V
    change Rep.shift K (Equiv.prodAssoc C B A).symm * Rep.shift K (Equiv.prodComm (B × A) C) *
        (Rep.shift K (Equiv.prodComm A B) ⊗ₖ (1 : Matrix C C K)) =
      Rep.shift K (Equiv.prodComm A (C × B)) * ((1 : Matrix A A K) ⊗ₖ
        Rep.shift K (Equiv.prodComm B C)) * Rep.shift K (Equiv.prodAssoc A B C)
    simp only [← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
    rfl
  · intro X
    apply @RepCat.hom_ext K H _ _ (J)
    let A := X.unmop.V
    change Rep.shift K (Equiv.punitProd A) = Rep.shift K (Equiv.prodPUnit A) *
      Rep.shift K (Equiv.prodComm Unit A) * (Rep.shift K (Equiv.refl Unit) ⊗ₖ (1 : Matrix A A K))
    simp only [← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
    rfl
  · intro X
    apply @RepCat.hom_ext K H _ _ (J)
    let A := X.unmop.V
    change Rep.shift K (Equiv.prodPUnit A) = Rep.shift K (Equiv.punitProd A) *
      Rep.shift K (Equiv.prodComm A Unit) * ((1 : Matrix A A K) ⊗ₖ Rep.shift K (Equiv.refl Unit))
    simp only [← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
    rfl

instance : (Q).functor.Monoidal := forwardMonoidal b hb hs
instance : (Q).inverse.Monoidal := (Q).inverseMonoidal
instance : (Q).IsMonoidal := by
  let := (Q).inverseMonoidal
  infer_instance

theorem matrix_flip (X Y : 𝒞ᴹᵒᵖ) :
    @RepCat.mat K H _ _ (J) _ _ (Functor.LaxMonoidal.μ (Q).functor X Y) =
      Rep.shift K (Equiv.prodComm X.unmop.V Y.unmop.V) := rfl

theorem inverse_matrix_flip (X Y : 𝓓) :
    RepCat.mat (Functor.LaxMonoidal.μ (Q).inverse X Y).unmop =
      Rep.shift K (Equiv.prodComm ((Q).inverse.obj Y).unmop.V ((Q).inverse.obj X).unmop.V) := by
  have h := (Q).functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  change (Q).functor.map (Functor.LaxMonoidal.μ (Q).inverse X Y) ≫ 𝟙 _ =
    Functor.OplaxMonoidal.δ (Q).functor ((Q).inverse.obj X) ((Q).inverse.obj Y) ≫
      (𝟙 _ ⊗ₘ 𝟙 _) at h
  rw [Category.comp_id, id_tensorHom_id, Category.comp_id] at h
  exact congrArg (@RepCat.mat K H _ _ (J) _ _) h

theorem inverse_matrix_unit :
    RepCat.mat (Functor.LaxMonoidal.ε (Q).inverse).unmop = (1 : Matrix Unit Unit K) := by
  have h := (Q).functor_map_ε_inverse_comp_counitIso_hom_app
  change (Q).functor.map (Functor.LaxMonoidal.ε (Q).inverse) ≫ 𝟙 _ =
    Functor.OplaxMonoidal.η (Q).functor at h
  rw [Category.comp_id] at h
  exact (congrArg (@RepCat.mat K H _ _ (J) _ _) h).trans (RepCat.shift_refl Unit)
end Copposite

end LeanK6.Divisibility.ProductCenter
end
