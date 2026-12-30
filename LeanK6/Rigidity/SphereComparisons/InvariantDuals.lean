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

public import LeanK6.ColoredSpheres.RibbonOperators.Block
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Contraction
public import LeanK6.ColoredSpheres.RibbonOperators.Walk
public import LeanK6.Algebra.Antipode.AntipodeCoproduct
public import LeanK6.ColoredSpheres.RibbonOperators.Dual
public import Mathlib.LinearAlgebra.Matrix.Dual
public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

/-! # Rigid duals of reversed ribbon words and transposition of inverse crossings -/

noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.AntipodeTrace LeanK6.TraceBounds.Diagonal
open LeanK6.ColoredSpheres.Braid.RibbonOperators

section FiniteAlgebra

variable {k J X : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [Module.Finite k J]
variable (E : Integral k J) (a : J →ₐ[k] Module.End k X)

theorem dualHaarExtension_mem (f : Dual k (invSpace a)) :
    f.comp (P E a) ∈ invSpace (dualAction k J a) := by
  intro g
  apply LinearMap.ext
  intro x
  change f (P E a (a (antipode k g) x)) =
    counit (R := k) g * f (P E a x)
  rw [P_action, map_smul, counit_antipode, smul_eq_mul]

def dualInvSpaceEquiv_sameHaar :
    Dual k (invSpace a) ≃ₗ[k] invSpace (dualAction k J a) where
  toFun f := ⟨f.comp (P E a), dualHaarExtension_mem E a f⟩
  invFun f := f.val.comp (invSpace a).subtype
  left_inv f := by
    apply LinearMap.ext
    intro x
    change f (P E a x.val) = f x
    rw [P_inv]
  right_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.val ((P E a x).val) = f.val x
    rw [P_val]
    have h := LinearMap.congr_fun (LeanK6.ColoredSpheres.Braid.RibbonOperators.inv_apply (dualAction k J a) f E.e) x
    change f.val (a (antipode k E.e) x) = counit (R := k) E.e * f.val x at h
    rw [Integral.antipode_e E, E.eps, one_mul] at h
    exact h
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  map_smul' r f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl

end FiniteAlgebra

section OriginalSplitting
open LeanK6.GroundField

variable {k J X : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X]
variable (E : Integral k J) (a : J →ₐ[k] Module.End k X)
variable {n : ℕ} {d : Fin n → ℕ}
variable (e : J ≃ₐ[k] SplitAlg k d)

/-- The normalized Haar dual equivalence on the original split algebra,
with finiteness supplied by the same splitting. -/
def originalSplitDualInvSpaceEquiv_sameHaar :
    Dual k (invSpace a) ≃ₗ[k] invSpace (dualAction k J a) := by
  letI : Module.Finite k (SplitAlg k d) := inferInstance
  letI : Module.Finite k J :=
    Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
  exact dualInvSpaceEquiv_sameHaar E a

theorem originalSplitDualInvSpaceEquiv_sameHaar_apply
    (f : Dual k (invSpace a)) :
    (originalSplitDualInvSpaceEquiv_sameHaar E a e f).val = f.comp (P E a) :=
  rfl

end OriginalSplitting
end LeanK6.PeriodMaps.InvariantIntegral
end

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.TraceBounds.Diagonal

namespace LeanK6.ColoredSpheres.Braid.Crossing

variable {k J V W : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Evaluates the given pair of dual covectors in reversed order. -/
def revDualEval (V W : Type*) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Module.Dual k W ⊗[k] Module.Dual k V →ₗ[k] Module.Dual k (V ⊗[k] W) :=
  (TensorProduct.dualDistrib k V W).comp
    (TensorProduct.comm k (Module.Dual k W) (Module.Dual k V)).toLinearMap

theorem revDualEval_tmul (f : Module.Dual k V) (g : Module.Dual k W)
    (x : V) (y : W) :
    revDualEval (k := k) V W (g ⊗ₜ[k] f) (x ⊗ₜ[k] y) = f x * g y := by
  simp only [revDualEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, TensorProduct.dualDistrib_apply]

theorem dualAction_read {M : Type*} [AddCommGroup M] [Module k M]
    (a : J →ₐ[k] Module.End k M) (u : J) (f : Module.Dual k M) (x : M) :
    dualAction k J a u f x = f (a (antipode k u) x) := rfl

/-- The positive crossing in the right sector of the reverse category is the transpose of
the inverse crossing on the two labels. -/
theorem reverseBlock_eval_eq_inverseTranspose_tmul
    (T : Crossing k J) (hs : Function.Involutive (antipode k (A := J)))
    (a : J →ₐ[k] Module.End k V) (b : J →ₐ[k] Module.End k W)
    (f : Module.Dual k V) (g : Module.Dual k W) (x : V) (y : W) :
    revDualEval (k := k) W V
        ((T.reverse hs).block (dualAction k J b) (dualAction k J a) (g ⊗ₜ[k] f))
        (y ⊗ₜ[k] x) =
      revDualEval (k := k) V W (g ⊗ₜ[k] f)
        ((T.block a b).symm (y ⊗ₜ[k] x)) := by
  rw [(T.reverse hs).block_tmul, T.block_symm_tmul]
  simp only [map_sum, LinearMap.sum_apply, revDualEval_tmul,
    reverse, dualAction_read]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hs (T.r i)]
  exact mul_comm _ _

end LeanK6.ColoredSpheres.Braid.Crossing
end

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.RegularTrace LeanK6.TraceBounds.Diagonal

variable {k J V W : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def sameReverseDualPair :
    Dual k W ⊗[k] Dual k V ≃ₗ[k] Dual k (V ⊗[k] W) :=
  (TensorProduct.comm k (Dual k W) (Dual k V)).trans
    (TensorProduct.dualDistribEquiv k V W)

theorem sameReverseDualPair_tmul (f : Dual k W) (h : Dual k V) (x : V) (y : W) :
    (sameReverseDualPair (k := k) (V := V) (W := W) (f ⊗ₜ[k] h)) (x ⊗ₜ[k] y) =
      h x * f y := by
  change (TensorProduct.dualDistribEquiv k V W
    (TensorProduct.comm k (Dual k W) (Dual k V) (f ⊗ₜ[k] h))) (x ⊗ₜ[k] y) = _
  rw [TensorProduct.comm_tmul]
  rw [TensorProduct.dualDistribEquiv_tmul_tmul, mul_comm]

theorem sameReverseDualPair_pure_functional
    (a : J →ₐ[k] Module.End k V) (b : J →ₐ[k] Module.End k W)
    (g : J) (f : Dual k W) (h : Dual k V) :
    (dualAction k J (pair a b)) g
      (sameReverseDualPair (k := k) (V := V) (W := W) (f ⊗ₜ[k] h)) =
    sameReverseDualPair (k := k) (V := V) (W := W)
      ((pair (dualAction k J b) (dualAction k J a)) g (f ⊗ₜ[k] h)) := by
  apply TensorProduct.ext'
  intro x y
  let U := sameReverseDualPair (k := k) (V := V) (W := W)
  change (U (f ⊗ₜ[k] h)) ((pair a b) (antipode k g) (x ⊗ₜ[k] y)) =
    (U ((pair (dualAction k J b) (dualAction k J a)) g (f ⊗ₜ[k] h))) (x ⊗ₜ[k] y)
  have hSg : pair a b (antipode k g) (x ⊗ₜ[k] y) =
      ∑ i ∈ (ℛ k g).index, a (antipode k ((ℛ k g).right i)) x ⊗ₜ[k]
        b (antipode k ((ℛ k g).left i)) y := by
    rw [pair_eq a b (antipode k g), antipode_comul k g]
    simp only [map_sum, LinearMap.sum_apply, pairAction_tmul]
  rw [hSg, pair_apply (dualAction k J b) (dualAction k J a) (ℛ k g) f h]
  simp only [map_sum, LinearMap.sum_apply, U, sameReverseDualPair_tmul] <;> rfl

end LeanK6.PeriodMaps.InvariantIntegral
end

-- Use the original ribbon word and action.
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
noncomputable section

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w}

theorem equivariant_trans
    {X Y Z : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    {a : J →ₐ[k] Module.End k X} {b : J →ₐ[k] Module.End k Y}
    {c : J →ₐ[k] Module.End k Z}
    (f : X ≃ₗ[k] Y) (g : Y ≃ₗ[k] Z)
    (hf : LeanK6.PeriodMaps.InvariantIntegral.Equivariant a b f.toLinearMap) (hg : LeanK6.PeriodMaps.InvariantIntegral.Equivariant b c g.toLinearMap) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant a c (f.trans g).toLinearMap := by
  intro t x
  exact (congrArg g (hf t x)).trans (hg t (f x))

theorem reverseDualPair_equiv
    {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (a : J →ₐ[k] Module.End k V) (b : J →ₐ[k] Module.End k W) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (pair (dualAction k J b) (dualAction k J a)) (dualAction k J (pair a b))
      (sameReverseDualPair (k := k) (V := V) (W := W)).toLinearMap := by
  intro g t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f h =>
    exact (sameReverseDualPair_pure_functional a b g f h).symm

def dualSimpleLabel (l : Label k J) : Label k J where
  X := Dual k l.X
  act := dualAction k J l.act

/-- Recursion on the carrier using the identity for the reverse of a word with a new first
letter. -/
def reverseDualWordCarrier (C : I → Label k J) :
    ∀ p : List I, Dual k (wordOf C p).X ≃ₗ[k]
      (wordOf (dualSimpleLabel ∘ C) p.reverse).X
  | [] => LinearMap.ringLmapEquivSelf k k k
  | i :: p =>
    let D : I → Label k J := dualSimpleLabel ∘ C
    let P := reverseDualWordCarrier C p
    let D₁ : Dual k (C i).X ≃ₗ[k] (wordOf D [i]).X :=
      (TensorProduct.rid k (Dual k (C i).X)).symm
    let U := sameReverseDualPair (k := k) (V := (C i).X) (W := (wordOf C p).X)
    (U.symm.trans ((TensorProduct.congr P D₁).trans (joinOf D p.reverse [i]))).trans
      (changeOf D (List.reverse_cons (a := i) (as := p)).symm)

theorem reverseDualWordCarrier_equiv (C : I → Label k J) (p : List I) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualAction k J (wordOf C p).act)
      (wordOf (dualSimpleLabel ∘ C) p.reverse).act
      (reverseDualWordCarrier C p).toLinearMap := by
  induction p with
  | nil =>
    intro g f
    change Module.Dual k k at f
    change f (counit (R := k) (antipode k g) * (1 : k)) =
      counit (R := k) g * f (1 : k)
    rw [counit_antipode]
    simpa only [smul_eq_mul] using map_smul f (counit (R := k) g) (1 : k)
  | cons i p ih =>
    let D : I → Label k J := dualSimpleLabel ∘ C
    let a := (C i).act
    let b := (wordOf C p).act
    let P := reverseDualWordCarrier C p
    let D₁ : Dual k (C i).X ≃ₗ[k] (wordOf D [i]).X :=
      (TensorProduct.rid k (Dual k (C i).X)).symm
    let U := sameReverseDualPair (k := k) (V := (C i).X) (W := (wordOf C p).X)
    have hU : LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualAction k J (pair a b))
        (pair (dualAction k J b) (dualAction k J a)) U.symm.toLinearMap :=
      equiv_symm _ _ _ (reverseDualPair_equiv a b)
    have h₁ : LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualAction k J a) (wordOf D [i]).act D₁.toLinearMap := by
      have hunit : (1 : k) ∈ invSpace (trivial (k := k) (J := J)) := by
        intro g
        rw [trivial_apply, smul_eq_mul]
      intro g x
      exact (pair_fixed_right (dualAction k J a) trivial g x hunit).symm
    have hT : LeanK6.PeriodMaps.InvariantIntegral.Equivariant (pair (dualAction k J b) (dualAction k J a))
        (pair (wordOf D p.reverse).act (wordOf D [i]).act)
        (TensorProduct.congr P D₁).toLinearMap := by
      exact LeanK6.PeriodMaps.InvariantIntegral.pair_map
        (dualAction k J b) (wordOf D p.reverse).act
        (dualAction k J a) (wordOf D [i]).act
        P.toLinearMap D₁.toLinearMap ih h₁
    have hJ := join_equiv D p.reverse [i]
    have hC := change_eq D (List.reverse_cons (a := i) (as := p)).symm
    exact equivariant_trans _ _ (equivariant_trans _ _
      hU (equivariant_trans _ _ hT hJ)) hC

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators
