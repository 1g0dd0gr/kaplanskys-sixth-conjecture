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

public import LeanK6.Divisibility.DiagonalObject.SurfaceBetaDetect
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 620000
namespace LeanK6.TraceBounds.Plank.NestedBeta
open Module Coalgebra HopfAlgebra LeanK6.RegularTrace
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal
open scoped TensorProduct

variable {K H Z Y I J : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (eZ : Basis I K Z) (eY : Basis J K Y)
variable (ρZ : H →ₐ[K] End K Z) (ρY : H →ₐ[K] End K Y)

local instance tripleGroup' {U : Type} [AddCommGroup U] [Module K U] : AddCommGroup (Triple K H U) := by
  letI : AddCommGroup (Dual K U ⊗[K] Dual K H) := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup (R := K) (M := Dual K U ⊗[K] Dual K H) (N := U)

def pairedDual : Dual K Z ⊗[K] Dual K Y ≃ₗ[K] Dual K (Z ⊗[K] Y) :=
  (eZ.dualBasis.tensorProduct eY.dualBasis).equivFun.trans (eZ.tensorProduct eY).dualBasis.equivFun.symm

theorem pairedDual_pure (ξ : Dual K Z) (η : Dual K Y) :
    pairedDual eZ eY (ξ ⊗ₜ[K] η) = TensorProduct.dualDistrib K Z Y (ξ ⊗ₜ[K] η) := by
  apply (eZ.tensorProduct eY).ext
  intro z
  rcases z with ⟨i,j⟩
  rw [Basis.tensorProduct_apply,TensorProduct.dualDistrib_apply]
  change (((eZ.tensorProduct eY).dualBasis.equivFun.symm)
    ((eZ.dualBasis.tensorProduct eY.dualBasis).equivFun (ξ ⊗ₜ[K] η))) (eZ i ⊗ₜ[K] eY j) = _
  have v := congrFun ((eZ.tensorProduct eY).dualBasis.equivFun.apply_symm_apply
    ((eZ.dualBasis.tensorProduct eY.dualBasis).equivFun (ξ ⊗ₜ[K] η))) (i,j)
  rw [Basis.dualBasis_equivFun,Basis.tensorProduct_apply,Basis.equivFun_apply,
    Basis.tensorProduct_repr_tmul_apply,Basis.dualBasis_repr,Basis.dualBasis_repr] at v
  exact v.trans (mul_comm ..)

def tensorRep : H →ₐ[K] End K (Z ⊗[K] Y) :=
  (Diagonal.pairAction ρZ ρY).comp (Bialgebra.comulAlgHom K H)

def prepareLeft : (Dual K (Z ⊗[K] Y) ⊗[K] Dual K H) ⊗[K] (Z ⊗[K] Y)
    ≃ₗ[K] (Dual K Y ⊗[K] Triple K H Z) ⊗[K] Y :=
  (TensorProduct.assoc K (Dual K (Z ⊗[K] Y) ⊗[K] Dual K H) Z Y).symm.trans
    (TensorProduct.congr 
      ((TensorProduct.congr
        ((TensorProduct.congr
          ((pairedDual eZ eY).symm.trans (TensorProduct.comm K (Dual K Z) (Dual K Y))) (.refl ..)).trans
          (TensorProduct.assoc K (Dual K Y) (Dual K Z) (Dual K H))) (.refl ..)).trans
        (TensorProduct.assoc K (Dual K Y) (Dual K Z ⊗[K] Dual K H) Z)) (.refl ..))

def nested : Triple K H (Z ⊗[K] Y) →ₗ[K] Dual K H :=
  (diagonalMap ρY).comp ((TensorProduct.map (TensorProduct.map LinearMap.id (diagonalMap ρZ))
      LinearMap.id).comp (prepareLeft (H:=H) eZ eY).toLinearMap)

abbrev pairDual (ξ : Dual K Z) (η : Dual K Y) :=
  pairedDual eZ eY (ξ ⊗ₜ[K] η)

theorem nested_pure (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y) :
    nested eZ eY ρZ ρY (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y)) =
      kernel ρY η y (kernel ρZ ξ z l) := by
  simp only [nested,prepareLeft,pureTensor,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply,TensorProduct.assoc_symm_tmul,TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply,TensorProduct.comm_tmul,TensorProduct.assoc_tmul,
    LinearEquiv.refl_apply,TensorProduct.map_tmul,LinearMap.id_apply,kernel_apply]

theorem nested_ext [FiniteDimensional K H] {W : Type} [AddCommGroup W] [Module K W]
    {F G : Triple K H (Z ⊗[K] Y) →ₗ[K] W}
    (h : ∀ ξ η l z y, F (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y)) =
      G (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y))) : F = G := by
  apply (((eZ.tensorProduct eY).dualBasis.tensorProduct
    (Module.finBasis K (Dual K H))).tensorProduct (eZ.tensorProduct eY)).ext
  rintro ⟨⟨⟨i,j⟩,a⟩,⟨r,t⟩⟩
  simp only [Basis.tensorProduct_apply]
  have η : pairDual eZ eY (eZ.dualBasis i) (eY.dualBasis j) =
      (eZ.tensorProduct eY).dualBasis (i,j) := by
    unfold pairDual pairedDual
    rw [LinearEquiv.trans_apply,← Basis.tensorProduct_apply]
    apply (eZ.tensorProduct eY).dualBasis.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext u
    rw [Basis.equivFun_self, Basis.equivFun_self]
  rw [←η]
  exact h (eZ.dualBasis i) (eY.dualBasis j) (Module.finBasis K (Dual K H) a) (eZ r) (eY t)

theorem kernel_beta (ρ : H →ₐ[K] End K Z) (ξ : Dual K Z) (l : Dual K H) (z : Z) :
    (kernel ρ ξ z l) 1 = l 1 * ξ z := by
  have h := LinearMap.congr_fun (close_open (sndAction ρ) (evaluate (K:=K) (H:=H) (U:=Z)))
    (pureTensor ξ l z)
  exact h.trans (evaluate_pure ξ l z)

theorem nested_close [FiniteDimensional K H] :
    close (nested eZ eY ρZ ρY) = close (diagonalMap (tensorRep ρZ ρY)) := by
  apply nested_ext eZ eY
  intro ξ η l z y
  simp only [close_apply,nested_pure,kernel_beta]
  change (l 1 * ξ z) * η y =
    (kernel (tensorRep ρZ ρY) (pairDual eZ eY ξ η) (z ⊗ₜ[K] y) l) 1
  rw [kernel_beta]; unfold pairDual
  rw [pairedDual_pure,TensorProduct.dualDistrib_apply,mul_assoc]

theorem tensor_rep_pure (h : H) (z : Z) (y : Y) :
    (tensorRep ρZ ρY) h (z ⊗ₜ[K] y) =
      ∑ i ∈ (ℛ K h).index, (ρZ ((ℛ K h).left i) z) ⊗ₜ[K] (ρY ((ℛ K h).right i) y) := by
  change Diagonal.pairAction ρZ ρY (comul h) (z ⊗ₜ[K] y) = _
  rw [← (ℛ K h).eq]
  simp only [map_sum,LinearMap.sum_apply,Diagonal.pairAction_tmul]

theorem tensor_dual_pure (h : H) (ξ : Dual K Z) (η : Dual K Y) :
    dualAction K H (tensorRep ρZ ρY) h (pairDual eZ eY ξ η) =
    ∑ i ∈ (ℛ K h).index, pairDual eZ eY
      (dualAction K H ρZ ((ℛ K h).right i) ξ) (dualAction K H ρY ((ℛ K h).left i) η) := by
  apply TensorProduct.ext'
  intro z y
  change pairDual eZ eY ξ η ((tensorRep ρZ ρY) (antipode K h) (z ⊗ₜ[K] y)) = _
  change pairDual eZ eY ξ η (Diagonal.pairAction ρZ ρY
    (comul (antipode K h)) (z ⊗ₜ[K] y)) = _
  rw [LeanK6.RegularTrace.antipode_comul]
  simp only [map_sum,LinearMap.sum_apply,Diagonal.pairAction_tmul,pairedDual_pure,TensorProduct.dualDistrib_apply]
  rfl

theorem kernel_left_cov {V : Type} [AddCommGroup V] [Module K V]
    (ρ : H →ₐ[K] End K V) (h : H) (η : Dual K V) (l : Dual K H) (v : V) :
    leftAction K H h (kernel ρ η v l) =
      ∑ i ∈ (ℛ K h).index, kernel ρ (dualAction K H ρ ((ℛ K h).left i) η) v
        (leftAction K H ((ℛ K h).right i) l) := by
  apply LinearMap.ext
  intro t
  have hk := (diagonalMap_equivariant ρ).1 h (pureTensor η l v) t
  simp only [fst_apply,map_sum,LinearMap.sum_apply,kernel_apply] at hk ⊢
  exact hk.symm

theorem kernel_right_cov {V : Type} [AddCommGroup V] [Module K V]
    (ρ : H →ₐ[K] End K V) (h : H) (η : Dual K V) (l : Dual K H) (v : V) :
    rightAction K H h (kernel ρ η v l) =
      ∑ i ∈ (ℛ K h).index, kernel ρ η (ρ ((ℛ K h).right i) v)
        (rightAction K H ((ℛ K h).left i) l) := by
  apply LinearMap.ext
  intro t
  have hk := (diagonalMap_equivariant ρ).2 h (pureTensor η l v) t
  simp only [snd_apply,map_sum,LinearMap.sum_apply,kernel_apply] at hk ⊢
  exact hk.symm

abbrev acted {V : Type} [AddCommGroup V] [Module K V] (ρ : H →ₐ[K] End K V) (v : V) :
    H →ₗ[K] V :=
  (LinearMap.applyₗ (R:=K) v).comp ρ.toLinearMap

def leftCols (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y) :
    H ⊗[K] (H ⊗[K] H) →ₗ[K] Dual K H :=
  ((nested eZ eY ρZ ρY).comp
    ((TensorProduct.mk K (Dual K (Z ⊗[K] Y) ⊗[K] Dual K H) (Z ⊗[K] Y)).flip (z ⊗ₜ[K] y))).comp
  ((TensorProduct.map (pairedDual eZ eY).toLinearMap LinearMap.id).comp
    ((TensorProduct.map (TensorProduct.comm K (Dual K Y) (Dual K Z)).toLinearMap LinearMap.id).comp
       ((TensorProduct.assoc K (Dual K Y) (Dual K Z) (Dual K H)).symm.toLinearMap.comp
        (TensorProduct.map (acted (dualAction K H ρY) η)
           (TensorProduct.map (acted (dualAction K H ρZ) ξ) (acted (leftAction K H) l))))))

theorem leftCols_pure (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y)
    (a b c : H) :
    leftCols eZ eY ρZ ρY ξ η l z y (a ⊗ₜ[K] (b ⊗ₜ[K] c)) =
      kernel ρY (dualAction K H ρY a η) y
        (kernel ρZ (dualAction K H ρZ b ξ) z (leftAction K H c l)) := by
  simp only [leftCols,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_symm_tmul,TensorProduct.comm_tmul,LinearMap.id_apply]
  exact nested_pure eZ eY ρZ ρY _ _ _ _ _

def rightCols (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y) :
    H ⊗[K] (H ⊗[K] H) →ₗ[K] Dual K H :=
  (nested eZ eY ρZ ρY).comp
    ((TensorProduct.map (TensorProduct.mk K (Dual K (Z ⊗[K] Y)) (Dual K H) (pairDual eZ eY ξ η))
      LinearMap.id).comp (TensorProduct.map (acted (rightAction K H) l)
      (TensorProduct.map (acted ρZ z) (acted ρY y))))

theorem rightCols_pure (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y)
    (a b c : H) :
    rightCols eZ eY ρZ ρY ξ η l z y (a ⊗ₜ[K] (b ⊗ₜ[K] c)) =
      kernel ρY η (ρY c y) (kernel ρZ ξ (ρZ b z) (rightAction K H a l)) := by
  simp only [rightCols,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply]
  exact nested_pure eZ eY ρZ ρY _ _ _ _ _


variable [FiniteDimensional K H]

theorem raw_pure (ξ : Dual K Z) (η : Dual K Y) (l : Dual K H) (z : Z) (y : Y) :
    ((pairDual eZ eY ξ η ⊗ₜ[K] l) ⊗ₜ[K] (z ⊗ₜ[K] y)) =
      pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y) := rfl

theorem nested_equivariant :
    Equivariant (fstAction (tensorRep ρZ ρY)) (sndAction (tensorRep ρZ ρY))
      (nested eZ eY ρZ ρY) := by
  constructor
  · intro h
    have e : (nested eZ eY ρZ ρY).comp (fstAction (tensorRep ρZ ρY) h) =
        (leftAction K H h).comp (nested eZ eY ρZ ρY) := by
      apply nested_ext eZ eY
      intro ξ η l z y
      change nested eZ eY ρZ ρY (fstAction (tensorRep ρZ ρY) h
        (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y))) =
        leftAction K H h (nested eZ eY ρZ ρY (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y)))
      simp only [fst_apply,nested_pure,kernel_left_cov,tensor_dual_pure,map_sum]
      simp only [pureTensor,TensorProduct.sum_tmul,map_sum]
      simp only [raw_pure,nested_pure,kernel_left_cov,kernel_right_cov,map_sum]
      let r := ℛ K h
      have hco := congrArg (leftCols eZ eY ρZ ρY ξ η l z y)
        (Coalgebra.sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
      simp only [map_sum,leftCols_pure] at hco
      exact hco
    intro x t
    exact congrArg (fun f : Dual K H => f t) (LinearMap.congr_fun e x)
  · intro h
    have e : (nested eZ eY ρZ ρY).comp (sndAction (tensorRep ρZ ρY) h) =
        (rightAction K H h).comp (nested eZ eY ρZ ρY) := by
      apply nested_ext eZ eY
      intro ξ η l z y
      change nested eZ eY ρZ ρY (sndAction (tensorRep ρZ ρY) h
        (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y))) =
        rightAction K H h (nested eZ eY ρZ ρY (pureTensor (pairDual eZ eY ξ η) l (z ⊗ₜ[K] y)))
      simp only [snd_apply,nested_pure,kernel_right_cov,tensor_rep_pure,map_sum]
      simp only [pureTensor,TensorProduct.tmul_sum,map_sum]
      simp only [raw_pure,nested_pure,kernel_left_cov,kernel_right_cov,map_sum]
      let r := ℛ K h
      have hco := congrArg (rightCols eZ eY ρZ ρY ξ η l z y)
        (Coalgebra.sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
      simp only [map_sum,rightCols_pure] at hco
      exact hco.symm
    intro x t
    exact congrArg (fun f : Dual K H => f t) (LinearMap.congr_fun e x)

variable {n : ℕ} {d : Fin n → ℕ} [hd : ∀ i, NeZero (d i)]
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

include b hb hs hd in
/-- Under the Hom isomorphism, nested evaluation with outer Y and inner Z gives Z ⊗ Y in
that order. -/
theorem nested_identified :
    nested eZ eY ρZ ρY = diagonalMap (tensorRep ρZ ρY) := by
  exact SurfaceSummands.beta_detect b hb hs (fstAction (tensorRep ρZ ρY))
    (sndAction (tensorRep ρZ ρY))
    (((eZ.tensorProduct eY).dualBasis.tensorProduct b.dualBasis).tensorProduct (eZ.tensorProduct eY))
    (triple_comm (tensorRep ρZ ρY))
    (nested_equivariant eZ eY ρZ ρY)
    (diagonalMap_equivariant (tensorRep ρZ ρY)) (nested_close eZ eY ρZ ρY)

end LeanK6.TraceBounds.Plank.NestedBeta
end
