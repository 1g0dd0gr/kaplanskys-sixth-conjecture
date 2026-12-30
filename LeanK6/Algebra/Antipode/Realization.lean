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

public import LeanK6.Algebra.Antipode.Represent
public import LeanK6.Algebra.Antipode.Action
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

public section

/-! # The two concrete actions on the diagonal H* -/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Coalgebra HopfAlgebra TensorProduct Module LeanK6.RegularTrace

variable (K H : Type*) [Field K] [Ring H] [HopfAlgebra K H]

/-- Dual representation precomposed with the antipode. -/
@[expose] def dualAction {U : Type*} [AddCommGroup U] [Module K U] (ρ : H →ₐ[K] Module.End K U) :
    H →ₐ[K] Module.End K (Dual K U) := by
  let f : H →ₗ[K] Module.End K (Dual K U) :=
    { toFun := fun a => (ρ (antipode K a)).dualMap
      map_add' := by
        intro a b
        ext η u
        simp only [LinearMap.dualMap_apply,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c a
        ext η u
        simp only [LinearMap.dualMap_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  apply AlgHom.ofLinearMap f
  · ext η u
    change η (ρ (antipode K 1) u) = η u
    rw [antipode_one,map_one,one_apply_eq_self]
  · intro a b
    ext η u
    change η (ρ (antipode K (a*b)) u) = η (ρ (antipode K b) (ρ (antipode K a) u))
    rw [antipode_product,map_mul,mul_apply_eq_comp]

@[expose] def leftAction : H →ₐ[K] Module.End K (Dual K H) :=
  dualAction K H (Algebra.lmul K H)

@[expose] def rightAction : H →ₐ[K] Module.End K (Dual K H) := by
  let f : H →ₗ[K] Module.End K (Dual K H) :=
    { toFun := fun a => (LinearMap.mulRight K a).dualMap
      map_add' := by
        intro a b
        ext η u
        simp only [LinearMap.dualMap_apply,LinearMap.mulRight_apply,mul_add,
          map_add,LinearMap.add_apply]
      map_smul' := by
        intro c a
        ext η u
        simp only [LinearMap.dualMap_apply,LinearMap.mulRight_apply,Algebra.mul_smul_comm,
          map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  apply AlgHom.ofLinearMap f
  · ext η u
    change η (u * 1) = η u
    rw [mul_one]
  · intro a b
    ext η u
    change η (u * (a*b)) = η ((u*a)*b)
    rw [mul_assoc]

theorem reg_comm (a b : H) : Commute (leftAction K H a) (rightAction K H b) := by
  change leftAction K H a * rightAction K H b = rightAction K H b * leftAction K H a
  ext η u
  change η (antipode K a * u * b) = η (antipode K a * (u*b))
  rw [mul_assoc]

theorem beta : Invariant (leftAction K H) (rightAction K H)
    (LinearMap.applyₗ (R := K) (1 : H)) := by
  apply close_invariant _ _ (LinearMap.id (R := K))
  constructor <;> intros <;> rfl

variable {K H} {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

@[expose] def pairAction (ρ : H →ₐ[K] Module.End K U) (σ : H →ₐ[K] Module.End K V) :
    H ⊗[K] H →ₐ[K] Module.End K (U ⊗[K] V) := by
  let F := (TensorProduct.lift (TensorProduct.mapBilinear (.id K) U V U V)).comp
    (TensorProduct.map ρ.toLinearMap σ.toLinearMap)
  apply Algebra.TensorProduct.algHomOfLinearMapTensorProduct F
  · intro a b c d
    simp only [F,LinearMap.comp_apply, TensorProduct.map_tmul,TensorProduct.lift.tmul,
      TensorProduct.mapBilinear_apply,AlgHom.toLinearMap_apply, map_mul,TensorProduct.map_mul]
  · simp only [F,LinearMap.comp_apply, TensorProduct.map_tmul,TensorProduct.lift.tmul,
      TensorProduct.mapBilinear_apply,AlgHom.toLinearMap_apply,map_one,TensorProduct.map_one]

theorem pairAction_tmul (ρ : H →ₐ[K] Module.End K U) (σ : H →ₐ[K] Module.End K V)
    (a b : H) (u : U) (v : V) :
    pairAction ρ σ (a ⊗ₜ[K] b) (u ⊗ₜ[K] v) = (ρ a u) ⊗ₜ[K] (σ b v) := by
  change TensorProduct.lift (TensorProduct.mapBilinear (.id K) U V U V)
    (TensorProduct.map ρ.toLinearMap σ.toLinearMap (a ⊗ₜ[K] b)) (u ⊗ₜ[K] v) = _
  rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,TensorProduct.mapBilinear_apply,
    TensorProduct.map_tmul]
  rfl

@[expose] def onFirst (V : Type*) [AddCommGroup V] [Module K V] (ρ : H →ₐ[K] Module.End K U) :
    H →ₐ[K] Module.End K (U ⊗[K] V) := by
  apply AlgHom.ofLinearMap ((LinearMap.rTensorHom V).comp ρ.toLinearMap)
  · change (ρ 1).rTensor V = 1
    rw [map_one]
    exact TensorProduct.map_one
  · intro a b
    change (ρ (a*b)).rTensor V = (ρ a).rTensor V * (ρ b).rTensor V
    rw [map_mul,LinearMap.rTensor_mul]

@[expose] def onSecond (V : Type*) [AddCommGroup V] [Module K V] (ρ : H →ₐ[K] Module.End K U) :
    H →ₐ[K] Module.End K (V ⊗[K] U) := by
  apply AlgHom.ofLinearMap ((LinearMap.lTensorHom V).comp ρ.toLinearMap)
  · change (ρ 1).lTensor V = 1
    rw [map_one]
    exact TensorProduct.map_one
  · intro a b
    change (ρ (a*b)).lTensor V = (ρ a).lTensor V * (ρ b).lTensor V
    rw [map_mul,LinearMap.lTensor_mul]

variable (ρ : H →ₐ[K] Module.End K U)

abbrev Triple (K H U : Type*) [Field K] [Ring H] [HopfAlgebra K H] [AddCommGroup U]
    [Module K U] := (Dual K U ⊗[K] Dual K H) ⊗[K] U

local instance tripleGroup : AddCommGroup (Triple K H U) := by
  letI : AddCommGroup (Dual K U ⊗[K] Dual K H) := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup (R := K) (M := Dual K U ⊗[K] Dual K H) (N := U)

@[expose] def pureTensor (η : Dual K U) (l : Dual K H) (v : U) : Triple K H U :=
  (η ⊗ₜ[K] l) ⊗ₜ[K] v

@[expose] def fstAction : H →ₐ[K] Module.End K (Triple K H U) :=
  onFirst (K := K) (H := H) (U := Dual K U ⊗[K] Dual K H) U ((pairAction (dualAction K H ρ) (leftAction K H)).comp (Bialgebra.comulAlgHom K H))

@[expose] def sndAction : H →ₐ[K] Module.End K (Triple K H U) :=
  (pairAction (onSecond (Dual K U) (rightAction K H)) ρ).comp (Bialgebra.comulAlgHom K H)

theorem fst_apply (η : Dual K U) (l : Dual K H) (v : U) (h : H) :
    fstAction ρ h (pureTensor η l v) =
      ∑ j ∈ (ℛ K h).index, pureTensor (dualAction K H ρ ((ℛ K h).left j) η)
        (leftAction K H ((ℛ K h).right j) l) v := by
  change ((pairAction (dualAction K H ρ) (leftAction K H) (comul h)).rTensor U)
    ((η ⊗ₜ[K] l) ⊗ₜ[K] v) = _
  rw [LinearMap.rTensor_tmul, ← (ℛ K h).eq]
  simp only [map_sum,LinearMap.sum_apply,pairAction_tmul,TensorProduct.sum_tmul,pureTensor]

theorem snd_apply (η : Dual K U) (l : Dual K H) (v : U) (h : H) :
    sndAction ρ h (pureTensor η l v) =
      ∑ j ∈ (ℛ K h).index, pureTensor η (rightAction K H ((ℛ K h).left j) l)
        (ρ ((ℛ K h).right j) v) := by
  change pairAction (onSecond (Dual K U) (rightAction K H)) ρ (comul h)
    ((η ⊗ₜ[K] l) ⊗ₜ[K] v) = _
  rw [← (ℛ K h).eq]
  simp only [map_sum,LinearMap.sum_apply,pairAction_tmul]
  apply Finset.sum_congr rfl
  intro j _
  change (((rightAction K H ((ℛ K h).left j)).lTensor (Dual K U)) (η ⊗ₜ[K] l))
    ⊗ₜ[K] _ = _
  rw [LinearMap.lTensor_tmul]
  rfl

@[expose] def evaluate : Dual K (Triple K H U) :=
  TensorProduct.lift (TensorProduct.lift
    ((LinearMap.lsmul K (Dual K U)).comp (LinearMap.applyₗ (R := K) (1 : H))).flip)

theorem evaluate_pure (η : Dual K U) (l : Dual K H) (v : U) :
    evaluate (pureTensor η l v) = l 1 * η v := by
  rw [evaluate,pureTensor,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
  rfl

theorem pure_ext {f g : Triple K H U →ₗ[K] V}
    (h : ∀ η l v, f (pureTensor η l v) = g (pureTensor η l v)) : f = g := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro z
  induction x using TensorProduct.inductionOn with
  | tmul η l => exact h η l z
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]

theorem triple_comm (a b : H) : Commute (fstAction ρ a) (sndAction ρ b) := by
  change fstAction ρ a * sndAction ρ b = sndAction ρ b * fstAction ρ a
  apply pure_ext (K := K) (H := H) (U := U) (V := Triple K H U)
  intro η l v
  simp only [mul_apply_eq_comp,snd_apply,fst_apply,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : leftAction K H ((ℛ K a).right i) (rightAction K H ((ℛ K b).left j) l) =
      rightAction K H ((ℛ K b).left j) (leftAction K H ((ℛ K a).right i) l) :=
    DFunLike.congr_fun (reg_comm K H _ _).eq l
  rw [h]

theorem eval_invariant :
    Invariant (fstAction ρ) (sndAction ρ) (evaluate (K := K) (H := H) (U := U)) := by
  apply (invariant_iff _ _ _).mpr
  intro h
  change ∀ x, ((evaluate (K := K) (H := H) (U := U)).comp (fstAction ρ h)) x = ((evaluate (K := K) (H := H) (U := U)).comp (sndAction ρ (antipode K h))) x
  apply DFunLike.congr_fun
  apply pure_ext (K := K) (H := H) (U := U) (V := K)
  intro η l v
  simp only [LinearMap.comp_apply,fst_apply,map_sum,evaluate_pure]
  change _ = (evaluate (K := K) (H := H) (U := U)) (pairAction (onSecond (Dual K U) (rightAction K H)) ρ
    (comul (antipode K h)) ((η ⊗ₜ[K] l) ⊗ₜ[K] v))
  rw [antipode_comul]
  simp only [map_sum,LinearMap.sum_apply,pairAction_tmul]
  apply Finset.sum_congr rfl
  intro j _
  let a := antipode K ((ℛ K h).left j)
  let b := antipode K ((ℛ K h).right j)
  change l (b * 1) * η (ρ a v) = (evaluate (K := K) (H := H) (U := U))
    (((rightAction K H b).lTensor (Dual K U) (η ⊗ₜ[K] l)) ⊗ₜ[K] (ρ a v))
  rw [LinearMap.lTensor_tmul]
  change _ = (evaluate (K := K) (H := H) (U := U)) (pureTensor η (rightAction K H b l) (ρ a v))
  rw [evaluate_pure]
  change _ = l (1 * b) * _
  rw [mul_one,one_mul]

/-- The diagonal action in coordinates. -/
theorem action_unique :
    ∃! g : Triple K H U →ₗ[K] Dual K H,
      Equivariant (fstAction ρ) (sndAction ρ) g ∧ close g = (evaluate (K := K) (H := H) (U := U)) ∧
      ∀ η l v h, g (pureTensor η l v) h =
        ∑ j ∈ (ℛ K h).index, l ((ℛ K h).left j) * η (ρ ((ℛ K h).right j) v) :=
  exists_action _ _ (triple_comm ρ) ρ pureTensor (snd_apply ρ)
    (evaluate (K := K) (H := H) (U := U)) (eval_invariant ρ) evaluate_pure

section Coordinates
open LeanK6.GroundField LeanK6.LocalBridge

variable {ι : Type*} [Fintype ι]

/-- The matrix entry of the right convolution operator in Hopf coordinates identifies the
operator in the valuation argument with the row and column obtained from the universal
property. -/
theorem action_entry (b : Basis ι K H) (η : Dual K U) (v : U) (i j : ι)
    (g : Triple K H U →ₗ[K] Dual K H) (hg : Equivariant (fstAction ρ) (sndAction ρ) g)
    (he : close g = (evaluate (K := K) (H := H) (U := U))) :
    g (pureTensor η (b.coord j) v) (b i) =
      coefficient (coordinates b Coalgebra.comul Coalgebra.counit (antipode K))
        (fun a => η (ρ (b a) v)) i j := by
  rw [action_coefficient _ _ ρ pureTensor (snd_apply ρ) g hg
    (by rw [he]; exact evaluate_pure)]
  let r := ℛ K (b i)
  have coord (a : ι) :
      GroundField.comul (coordinates b Coalgebra.comul Coalgebra.counit (antipode K)) i j a =
        ∑ z ∈ r.index, b.coord j (r.left z) * b.coord a (r.right z) := by
    change (b.tensorProduct b).coord (j,a) (Coalgebra.comul (b i)) = _
    rw [← r.eq,map_sum]
    simp only [Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]
  have repr (x : H) : η (ρ x v) = ∑ a, b.coord a x * η (ρ (b a) v) := by
    have hx : x = ∑ a, b.coord a x • b a := (b.sum_repr x).symm
    conv_lhs => rw [hx]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [coefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    LeanK6.LocalBridge.rightMul,Matrix.of_apply,coord, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [repr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ac_rfl

/-- The linear map to the diagonal object. -/
@[expose] def diagonalMap : Triple K H U →ₗ[K] Dual K H :=
  openForm (sndAction ρ) (evaluate (K := K) (H := H) (U := U))

theorem diagonalMap_equivariant :
    Equivariant (fstAction ρ) (sndAction ρ) (diagonalMap ρ) :=
  open_equivariant _ _ (triple_comm ρ) _ (eval_invariant ρ)

/-- The specialization uses only the given linear actions. -/
theorem diagonalMap_entry (b : Basis ι K H) (η : Dual K U) (v : U) (i j : ι) :
    diagonalMap ρ (pureTensor η (b.coord j) v) (b i) =
      coefficient (coordinates b Coalgebra.comul Coalgebra.counit (antipode K))
        (fun a => η (ρ (b a) v)) i j :=
  action_entry ρ b η v i j _ (diagonalMap_equivariant ρ) (close_open _ _)

end Coordinates
end LeanK6.TraceBounds.Diagonal
