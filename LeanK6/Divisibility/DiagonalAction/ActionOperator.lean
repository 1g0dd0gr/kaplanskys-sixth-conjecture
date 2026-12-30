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
public import LeanK6.Divisibility.DiagonalAction.ActionEvaluation
public import LeanK6.Divisibility.DiagonalAction.ActionCoherence
public import LeanK6.Divisibility.ProductActions.RDFeed
public import LeanK6.Divisibility.ProductActions.RDBetaNest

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
set_option maxHeartbeats 180000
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
local notation "U₀" => fixed b hb be hbe he (𝟙_ 𝓒)
local notation "k₀" => Basis.singleton Unit K

open ProductCenter
open LeanK6.Flag.TensorSlots
open scoped Matrix

def inputPair (U : 𝓒) : ProductCenter.Pair K 𝓒 := ⟨dualRep U,U⟩

def input (U : 𝓒) : 𝓔 := (ordinary b hb be hbe).obj (inputPair U)

local notation "X₀" => input b hb be hbe
local notation "β" => diagonalBeta b hb hs be hbe he

def evaluation : (U₀).obj (B₀) ⟶ 𝟙_ 𝓒 :=
  ∑ i, (U₀).map (projection b hb hs be hbe i) ≫ termEval b hb hs be hbe he i

theorem evaluation_eq : evaluation b hb hs be hbe he = β :=
  (beta_sum_right b hb hs be hbe he).symm

def target (U : 𝓒) : (U₀).obj (X₀ U ⊗ B₀) ⟶ 𝟙_ 𝓒 :=
  (assocIso b hb be hbe he (X₀ U) (B₀) (𝟙_ 𝓒)).hom ≫
    (externalIso b hb be hbe (inputPair U) ((U₀).obj (B₀))).hom ≫
    (dualRep U ◁ evaluation b hb hs be hbe he) ▷ U ≫
    (ρ_ (dualRep U)).hom ▷ U ≫ leftEval U

omit hd in
theorem target_as_acting (U : 𝓒) :
    target b hb hs be hbe he U =
    (assocIso b hb be hbe he (X₀ U) (B₀) (𝟙_ 𝓒)).hom ≫
      (acting b hb be hbe he (X₀ U)).map (evaluation b hb hs be hbe he) ≫
      (removeOne b hb be hbe he (inputPair U)).hom ≫ leftEval U := by
  have h := acting_external b hb be hbe he (inputPair U) (evaluation b hb hs be hbe he)
  have h' := congrArg (fun f => (assocIso b hb be hbe he (X₀ U) (B₀) (𝟙_ 𝓒)).hom ≫ f ≫
    (ρ_ (dualRep U)).hom ▷ U ≫ leftEval U) h.symm
  simp only [Category.assoc] at h'
  rw [removeOne,Iso.trans_hom,Category.assoc]
  exact h'

def operator (U : 𝓒) : X₀ U ⊗ B₀ ⟶ B₀ :=
  (represent b hb hs be hbe he _).symm (target b hb hs be hbe he U)

theorem operator_equation (U : 𝓒) :
    (U₀).map (operator b hb hs be hbe he U) ≫ β = target b hb hs be hbe he U := by
  rw [← represent_apply,operator,LinearEquiv.apply_symm_apply]

theorem operator_unique (U : 𝓒) (f : X₀ U ⊗ B₀ ⟶ B₀)
    (h : (U₀).map f ≫ β = target b hb hs be hbe he U) : f = operator b hb hs be hbe he U := by
  apply (represent b hb hs be hbe he _).injective
  rw [represent_apply,represent_apply,operator_equation,h]

theorem beta_entry (j : BlockIx d) :
    RepCat.mat β () (j,()) = b.dualBasis j 1 := by
  have e := beta_sum_value b hb hs be hbe he
  let r := withUnit (X := diagSum K d) e₀
  have z := congrArg (LinearMap.toMatrix r k₀) e
  rw [LinearMap.toMatrix_toLin] at z
  refine (congrArg (fun f : Matrix Unit ((B₀).V × Unit) K => f () (j,())) z).trans ?_
  rw [LinearMap.toMatrix_apply,Basis.singleton_repr]
  have q : litBeta K d = (LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap :=
    (beta_sum b hb hs).symm
  rw [q]
  dsimp only [r,withUnit]
  rw [Basis.reindex_apply,sumBasis,Basis.map_apply]
  change sumIso b hs ((sumIso b hs).symm (b.dualBasis j)) 1 = _
  rw [LinearEquiv.apply_symm_apply]

omit hd in
theorem target_matrix (A : Matrix Unit (W × Unit) K) (i j : V) (a : W) :
    (Rep.down K V * Rep.shift K (Equiv.prodPUnit (V × V)) *
      ((1 : Matrix (V × V) (V × V) K) ⊗ₖ A) *
        Rep.shift K (Equiv.prodAssoc (V × V) W Unit)) () (((i,j),a),()) =
      A () (a,()) * (1 : Matrix V V K) i j := by
  rw [Rep.mul_shift,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Rep.mul_shift,Matrix.kronecker_apply,Rep.down,Matrix.of_apply,
    Equiv.prodAssoc_apply,Equiv.prodPUnit_apply,Matrix.one_apply,Prod.mk.injEq,
    ite_and,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,mul_one]
  simp

theorem target_entry (U : 𝓒) (i j : U.V) (a : BlockIx d) :
    RepCat.mat (target b hb hs be hbe he U) () (((i,j),a),()) =
      b.dualBasis a 1 * (1 : Matrix U.V U.V K) i j := by
  rw [target_as_acting,evaluation_eq,RepCat.mat_comp,RepCat.mat_comp,RepCat.mat_comp,removeOne_mat,acting_map]
  exact (target_matrix (V := U.V) (W := BlockIx d) (RepCat.mat β) i j a).trans
    (congrArg (fun x => x * (1 : Matrix U.V U.V K) i j) (beta_entry b hb hs be hbe he a))

include hb in
omit hd in
theorem close_orbit (U : Action (matrixTable d) K V) (x y : V) (j : BlockIx d) :
    ∑ i, b.dualBasis i 1 * orbit (read b) U (x,y) i j =
      b.dualBasis j 1 * (1 : Matrix V V K) x y := by
  rw [orbit_eq b hb]
  let e := Plank.std K V
  let l := kernel (realize b hb U) (e.coord x) (e y) (b.dualBasis j)
  have eq := congrArg (fun f : Dual K H => f 1) (b.dualBasis.sum_repr l)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at eq
  trans l 1
  · refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply,mul_comm]
  · rw [show l 1 = _ from NestedBeta.kernel_beta (realize b hb U) (e.coord x) (b.dualBasis j) (e y)]
    simp [e,Plank.std,Basis.coord_apply,Matrix.one_apply,Pi.single_apply]

omit hd in
theorem action_unique {ι : Type} [Fintype ι] {t : Table ι}
    {R S : Action t K V} (h : ∀ i, R.mat i = S.mat i) : R = S := by
  have e := funext h
  cases R
  cases S
  cases e
  rfl

omit hd in
theorem dual_act {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
    (e : Basis ι K H) (et : Fits e t) (U : Action t K V) :
    toAct e et (dualRep (General.rep e et U)).ρ = TraceBounds.Center.dual e et U := by
  apply action_unique
  intro a
  change Rep.dual (Block.actionHom e et U) (e a) = _
  have q := Plank.realize_dual e et U a
  change LinearMap.toMatrix (Plank.std K V) (Plank.std K V)
    (chart (Plank.std K V) (Block.actionHom e et U) (HopfAlgebra.antipode K (e a))) = _ at q
  rw [chart_matrix] at q
  rw [Rep.dual_apply,q,Matrix.transpose_transpose]

omit hd in
theorem input_basis (U : Action (matrixTable d) K V) (a c : BlockIx d) :
    (toAct be hbe (X₀ (General.rep b hb U)).ρ).mat (a,c) =
      (TraceBounds.Center.dual b hb U).mat a ⊗ₖ U.mat c := by
  refine (outer_basis b hb be hbe (inputPair (General.rep b hb U)) a c).trans ?_
  change (toAct b hb (dualRep (General.rep b hb U)).ρ).mat a ⊗ₖ
    Block.actionHom b hb U (b c) = _
  rw [dual_act,Block.basis_entry]

def actionMap (U : Action (matrixTable d) K V) :
    X₀ (General.rep b hb U) ⊗ B₀ ⟶ B₀ :=
  RepCat.ofMat (State.op (orbit (read b) U)) (by
    apply (mem_arrows be hbe _ _ _).mp
    let R := X₀ (General.rep b hb U)
    change State.good
      (toAct be hbe (Rep.pair R.ρ (B₀).ρ))
      (toAct be hbe (B₀).ρ) _
    rw [toAct_pair,diagonal_act]
    exact Plank.feed b hb U he (read_valid be hbe) (toAct be hbe R.ρ)
      (input_basis b hb be hbe U))

theorem actionMap_equation (U : Action (matrixTable d) K V) :
    (U₀).map (actionMap b hb be hbe he U) ≫ β =
      target b hb hs be hbe he (General.rep b hb U) := by
  apply RepCat.hom_ext
  ext ⟨⟩ ⟨⟨⟨x,y⟩,j⟩,⟨⟩⟩
  rw [target_entry,RepCat.mat_comp,fixed_map,actionMap,RepCat.mat_ofMat,Matrix.mul_apply]
  change ∑ i : BlockIx d × Unit, RepCat.mat β () i *
    (State.op (orbit (read b) U) ⊗ₖ (1 : Matrix Unit Unit K)) i (((x,y),j),()) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Matrix.kronecker_apply,
    Matrix.one_apply_eq,mul_one,State.op,Matrix.of_apply]
  refine Eq.trans ?_ (close_orbit b hb U x y j)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => z * orbit (read b) U (x,y) i j)
    (beta_entry b hb hs be hbe he i)

theorem operator_matrix (U : Action (matrixTable d) K V) :
    RepCat.mat (operator b hb hs be hbe he (General.rep b hb U)) =
      State.op (orbit (read b) U) := by
  rw [← operator_unique b hb hs be hbe he _ _ (actionMap_equation b hb hs be hbe he U)]
  rfl

end LeanK6.Divisibility.DiagonalAction
end
