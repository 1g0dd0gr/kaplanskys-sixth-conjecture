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

public import LeanK6.Algebra.Antipode.Invariance

public section

/-! # Evaluation at the unit determines the diagonal insertion (§7.2) -/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Module Coalgebra HopfAlgebra TensorProduct

variable {K H U : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup U] [Module K U]

local instance betaTripleGroup : AddCommGroup (Triple K H U) := by
  letI : AddCommGroup (Dual K U ⊗[K] Dual K H) := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup (R := K) (M := Dual K U ⊗[K] Dual K H) (N := U)

/-- The two invariant factors of an insertion induce an equivariant
endomorphism of the same diagonal object. -/
theorem kernel_equivariant_of_fixed (ρ : H →ₐ[K] End K U)
    (η : Dual K U) (v : U)
    (hη : ∀ h : H, dualAction K H ρ h η = counit (R := K) h • η)
    (hv : ∀ h : H, ρ h v = counit (R := K) h • v) :
    Equivariant (leftAction K H) (rightAction K H) (kernel ρ η v) := by
  constructor
  · intro a l b
    have ev := (diagonalMap_equivariant ρ).1 a (pureTensor η l v) b
    have eq : fstAction ρ a (pureTensor η l v) =
        pureTensor η (leftAction K H a l) v := by
      rw [fst_apply]
      simp only [hη, pureTensor, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
        ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum]
      congr 3
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, RingHom.id_apply] using
        (congrArg (fun h : H => leftAction K H h l) (sum_counit_smul (ℛ K a)))
    rw [eq] at ev
    exact ev
  · intro a l b
    have ev := (diagonalMap_equivariant ρ).2 a (pureTensor η l v) b
    have eq : sndAction ρ a (pureTensor η l v) =
        pureTensor η (rightAction K H a l) v := by
      rw [snd_apply]
      have hl : (∑ j ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).right j) •
          rightAction K H ((ℛ K a).left j) l) = rightAction K H a l := by
        simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          AlgHom.toLinearMap_apply, RingHom.id_apply] using
          (congrArg (fun h : H => rightAction K H h l) (right_counit (ℛ K a)))
      conv_rhs => rw [← hl]
      simp only [hv, pureTensor, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [eq] at ev
    exact ev

/-- Injectivity of evaluation at β for equivariant maps on the same B. -/
@[expose] def BetaExt (K H : Type*) [Field K] [Ring H] [HopfAlgebra K H] : Prop :=
  ∀ {G L : End K (Dual K H)},
    Equivariant (leftAction K H) (rightAction K H) G →
    Equivariant (leftAction K H) (rightAction K H) L →
    close G = close L → G = L

theorem betaExt_open_close : BetaExt K H := by
  intro G L hG hL h
  exact (open_close _ _ G hG).symm.trans ((congrArg (openForm _) h).trans (open_close _ _ L hL))

/-- The manuscript's evaluation against β, then uniqueness under the
representing property, gives the scalar insertion before taking trace. -/
theorem kernel_scalar_of_beta_ext (hβ : BetaExt K H) (ρ : H →ₐ[K] End K U)
    (η : Dual K U) (v : U)
    (hη : ∀ h : H, dualAction K H ρ h η = counit (R := K) h • η)
    (hv : ∀ h : H, ρ h v = counit (R := K) h • v) :
    kernel ρ η v = η v • (1 : End K (Dual K H)) := by
  let A := leftAction K H
  let B := rightAction K H
  let F : End K (Dual K H) := η v • 1
  have hF : Equivariant A B F := by
    constructor <;> intros <;> rfl
  have hk : Equivariant A B (kernel ρ η v) := kernel_equivariant_of_fixed ρ η v hη hv
  have hc : close (kernel ρ η v) = close F := by
    ext l
    change close (diagonalMap ρ) (pureTensor η l v) = _
    rw [diagonalMap, close_open, evaluate_pure]
    change l 1 * η v = η v * l 1
    exact mul_comm _ _
  exact hβ hk hF hc

theorem kernel_scalar_via_beta (ρ : H →ₐ[K] End K U)
    (η : Dual K U) (v : U)
    (hη : ∀ h : H, dualAction K H ρ h η = counit (R := K) h • η)
    (hv : ∀ h : H, ρ h v = counit (R := K) h • v) :
    kernel ρ η v = η v • (1 : End K (Dual K H)) :=
  kernel_scalar_of_beta_ext betaExt_open_close ρ η v hη hv

end LeanK6.TraceBounds.Diagonal

noncomputable section
namespace LeanK6.TraceBounds.Diagonal
open Module Coalgebra HopfAlgebra TensorProduct

variable {K H V I : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [AddCommGroup V] [Module K V] [Fintype I]

local instance betaWordGroup : AddCommGroup (Word K V) := TensorProduct.addCommGroup

/-- The manuscript's coevaluation with F on the primal leg, in the
same dual-first order as the word U. -/
@[expose] def wordInsert (e : Basis I K V) (F : End K V) : Word K V :=
  ∑ i, e.coord i ⊗ₜ[K] F (e i)

theorem wordInsert_end (e : Basis I K V) (F : End K V) :
    dualTensorHom K V V (wordInsert e F) = F := by
  ext z
  rw [wordInsert, map_sum]
  simp only [LinearMap.sum_apply, dualTensorHom_apply, ← map_smul]
  rw [← map_sum]
  simpa only [Basis.coord_apply] using congrArg F (e.sum_repr z)

theorem wordAction_end (ρ : H →ₐ[K] End K V) (h : H) (z : Word K V) :
    dualTensorHom K V V (wordAction ρ h z) =
      ∑ j ∈ (ℛ K h).index, ρ ((ℛ K h).right j) * dualTensorHom K V V z *
          ρ (antipode K ((ℛ K h).left j)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx,hy, mul_add, add_mul, Finset.sum_add_distrib]
  | tmul η v =>
    rw [word_apply]
    ext z
    simp only [map_sum, LinearMap.sum_apply, dualTensorHom_apply, mul_apply_eq_comp, map_smul]
    rfl

theorem fixed_of_commuting (e : Basis I K V)
    (ρ : H →ₐ[K] End K V) (hs : Function.Involutive (antipode K (A := H)))
    (F : End K V) (hF : ∀ h, F * ρ h = ρ h * F) (h : H) :
    wordAction ρ h (wordInsert e F) = counit (R := K) h • wordInsert e F := by
  classical
  have : Module.Finite K V := Module.Finite.of_basis e
  apply (dualTensorHomEquiv K V V).injective
  change dualTensorHom K V V (wordAction ρ h (wordInsert e F)) =
    dualTensorHom K V V (counit (R := K) h • wordInsert e F)
  rw [wordAction_end, map_smul, wordInsert_end]
  simp only [← hF, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, reverse_cancel' hs]
  simp only [map_smul,map_one,mul_smul_comm,mul_one]

theorem swap_wordInsert (e : Basis I K V) (F G : End K V) :
    swapPair (wordInsert e F) (wordInsert e G) = LinearMap.trace K V (F * G) := by
  classical
  have h (η : Dual K V) (v : V) :
      swapPair (wordInsert e F) (η ⊗ₜ[K] v) = η (F v) := by
    rw [wordInsert, map_sum]
    simp only [LinearMap.sum_apply,swap_apply]
    calc
      _ = η (F (∑ i, e.coord i v • e i)) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [show (∑ i, e.coord i v • e i) = v from e.sum_repr v]
  rw [LinearMap.trace_eq_matrix_trace K e]
  simp only [Matrix.trace, Matrix.diag_apply]
  change swapPair (wordInsert e F) (∑ j, e.coord j ⊗ₜ[K] G (e j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [LinearMap.toMatrix_apply, Basis.coord_apply, mul_apply_eq_comp] using
    h (e.coord i) (G (e i))

theorem insertion_trace_of_beta_ext (hβ : BetaExt K H) (e : Basis I K V)
    (ρ : H →ₐ[K] End K V) (hs : Function.Involutive (antipode K (A := H)))
    (F G : End K V) (hF : ∀ h, F * ρ h = ρ h * F) (hG : ∀ h, G * ρ h = ρ h * G) :
    tested ρ (wordInsert e F) (wordInsert e G) =
      LinearMap.trace K V (F * G) * LinearMap.trace K (Dual K H) (1 : End K (Dual K H)) := by
  change LinearMap.trace K (Dual K H)
    (kernel (wordAction ρ) (swapPair (wordInsert e F)) (wordInsert e G)) = _
  rw [kernel_scalar_of_beta_ext hβ, map_smul, swap_wordInsert, smul_eq_mul]
  · intro h
    rw [← swap_action ρ hs, fixed_of_commuting e ρ hs F hF, map_smul]
  · exact fixed_of_commuting e ρ hs G hG

theorem insertion_trace_via_beta (e : Basis I K V)
    (ρ : H →ₐ[K] End K V) (hs : Function.Involutive (antipode K (A := H)))
    (F G : End K V) (hF : ∀ h, F * ρ h = ρ h * F) (hG : ∀ h, G * ρ h = ρ h * G) :
    tested ρ (wordInsert e F) (wordInsert e G) =
      LinearMap.trace K V (F * G) * LinearMap.trace K (Dual K H) (1 : End K (Dual K H)) :=
  insertion_trace_of_beta_ext betaExt_open_close e ρ hs F G hF hG

end LeanK6.TraceBounds.Diagonal
