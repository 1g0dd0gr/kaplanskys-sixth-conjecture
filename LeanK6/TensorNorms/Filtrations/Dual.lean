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

public import LeanK6.TensorNorms.Filtrations.Letter
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! # Duality of Yetter--Drinfeld pairs in the involutive case

The transpose acts on both sets of matrices. In the compatibility
equation the matrix transposition interchanges the two coefficient
families and the antipode reverses convolution.
-/

noncomputable section
namespace LeanK6.TraceBounds.Center

open Module LeanK6.GroundField LeanK6.LocalBridge LeanK6.Power.Half Matrix
open scoped Kronecker TensorProduct

variable {K H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι]
    (b : Basis ι K H) {t : Table ι}
    {V : Type*} [Fintype V] [DecidableEq V]

local notation "S" => HopfAlgebra.antipode K (A := H)
local notation "σ" => antipode (read b)
local notation "δ" => comul (read b)

theorem anti_exp (a : ι) : S (b a) = ∑ i, σ a i • b i :=
  (b.sum_repr _).symm

theorem anti_eps (a : ι) :
    ∑ i, σ a i * counit (read b) i = counit (read b) a := by
  have h := HopfAlgebra.counit_antipode (R := K) (b a)
  rw [anti_exp] at h
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

theorem anti_delta (a i j : ι) :
    ∑ g, σ a g * δ g i j = ∑ u, ∑ v, δ a u v * (σ v i * σ u j) := by
  let Q := (TensorProduct.map S S).comp (TensorProduct.comm K H H).toLinearMap
  have he : Coalgebra.comul (S (b a)) = Q (Coalgebra.comul (b a)) := by
    rw [LeanK6.RegularTrace.antipode_comul, ← (Coalgebra.Repr.arbitrary K (b a)).eq]
    simp only [Q, map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
      TensorProduct.map_tmul]
  have hδ : Coalgebra.comul (R := K) (b a) = ∑ u, ∑ v, δ a u v • (b u ⊗ₜ[K] b v) := by
    have h := (b.tensorProduct b).sum_repr (Coalgebra.comul (R := K) (b a))
    rw [Fintype.sum_prod_type] at h
    simpa only [Basis.tensorProduct_apply,comul,LeanK6.Power.Half.read,coordinates,
      Basis.coord_apply] using h.symm
  rw [anti_exp,hδ] at he
  have h := congrArg ((b.tensorProduct b).coord (i,j)) he
  simp only [Q,map_sum,map_smul,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
    TensorProduct.map_tmul,smul_eq_mul] at h
  simpa only [comul,antipode,LeanK6.Power.Half.read,coordinates,Basis.coord_apply,
    Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm] using h

def rep (R : Action t K V) := b.constr K R.mat

def dual (hb : Fits b t) (R : Action t K V) : Action t K V := by
  let f := rep b R
  have hf (a : ι) : f (b a) = R.mat a := Basis.constr_basis _ _ _ _
  have coord (h : H) : f h = ∑ i, b.coord i h • R.mat i := by
    have hx : h = ∑ i, b.coord i h • b i := (b.sum_repr _).symm
    conv_lhs => rw [hx]
    simp only [map_sum,map_smul,hf]
  have hu : f 1 = 1 := by simp only [coord,hb.1,R.unit]
  have hm : ∀ a c, f (a*c) = f a * f c := by
    apply f.map_mul_iff.mpr
    refine b.ext fun a => b.ext fun c => ?_
    change f (b a * b c) = f (b a) * f (b c)
    rw [coord,hf,hf]
    simp only [hb.2,R.mul]
  refine ⟨fun a => (f (S (b a)))ᵀ,?_,?_⟩
  · have h : ∑ i, (t.unitCoeff i : K) • b i = 1 := by
      simp only [← hb.1]
      exact b.sum_repr _
    simp only [← Matrix.transpose_smul,← Matrix.transpose_sum,← map_smul,← map_sum,
      h,HopfAlgebra.antipode_one,hu,Matrix.transpose_one]
  · intro i j
    have h : ∑ k, (t.mulCoeff i j k : K) • b k = b i * b j := by
      simp only [← hb.2]
      exact b.sum_repr _
    simp only [← Matrix.transpose_smul,← Matrix.transpose_sum,← map_smul,← map_sum,h,
      LeanK6.RegularTrace.antipode_product,hm,Matrix.transpose_mul]

theorem dual_entry (hb : Fits b t) (R : Action t K V) (i : ι) :
    (dual b hb R).mat i = (∑ j, σ i j • R.mat j)ᵀ := by
  change (rep b R (S (b i)))ᵀ = _
  rw [anti_exp]
  simp only [map_sum,map_smul,rep,Basis.constr_basis]

def dualCo (A : Coaction (read b) V) : Coaction (read b) V where
  mat i := (∑ j, σ j i • A.mat j)ᵀ
  counital := by
    simp only [← Matrix.transpose_smul,← Matrix.transpose_sum,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,mul_comm (counit _ _),anti_eps,A.counital,Matrix.transpose_one]
  coassoc a c := by
    simp only [← Matrix.transpose_smul,← Matrix.transpose_sum,← Matrix.transpose_mul]
    congr 1
    simp only [Matrix.sum_mul,Matrix.smul_mul]
    simp only [Matrix.mul_sum,Matrix.mul_smul,A.coassoc,Finset.smul_sum,smul_smul]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_smul]
    congr 1
    conv_rhs => simp only [mul_comm (δ _ _ _)]
    rw [anti_delta,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def flip (f : ι → H) : ι → H :=
  fun i => ∑ j, σ i j • S (f j)

theorem flip_base (hS : Function.Involutive S) : flip b b = b := by
  funext i
  simp only [flip,← map_smul,← map_sum,← anti_exp,hS (b i)]

private theorem swap (P : ι → ι → ι → ι → H) :
    (∑ i, ∑ j, ∑ k, ∑ l, P i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, P i j k l := by
  have h : (∑ u : ι × ι, ∑ v : ι × ι, P u.1 u.2 v.1 v.2) =
      ∑ v : ι × ι, ∑ u : ι × ι, P u.1 u.2 v.1 v.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem flip_conv (f g : ι → H) :
    flip b (CompatibleActionCoaction.conv (read b) f g) = CompatibleActionCoaction.conv (read b) (flip b g) (flip b f) := by
  funext h
  simp only [flip,CompatibleActionCoaction.conv,Finset.sum_mul,smul_mul_assoc]
  simp only [map_sum,map_smul,Finset.smul_sum,smul_smul,Finset.mul_sum,mul_smul_comm,
    LeanK6.RegularTrace.antipode_product]
  conv_lhs => rw [Finset.sum_comm]; enter [2,a]; rw [Finset.sum_comm]
  conv_rhs => rw [swap,Finset.sum_comm]
  simp only [← Finset.sum_smul,anti_delta]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (σ _ _)]

theorem left_dual (hb : Fits b t) (R : Action t K V) (A : Coaction (read b) V) (i j : V) :
    CompatibleActionCoaction.left b (dual b hb R) (dualCo b A) i j = flip b (CompatibleActionCoaction.right b R A j i) := by
  funext h
  simp only [CompatibleActionCoaction.left,CompatibleActionCoaction.right,flip,dualCo,dual_entry,← Matrix.transpose_mul,Matrix.transpose_apply]
  simp only [Matrix.sum_mul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_smul,map_sum,map_smul,anti_exp,Finset.smul_sum,smul_smul]
  conv_lhs => rw [Finset.sum_comm]; enter [2,a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ring

theorem right_dual (hb : Fits b t) (R : Action t K V) (A : Coaction (read b) V) (i j : V) :
    CompatibleActionCoaction.right b (dual b hb R) (dualCo b A) i j = flip b (CompatibleActionCoaction.left b R A j i) := by
  funext h
  simp only [CompatibleActionCoaction.left,CompatibleActionCoaction.right,flip,dualCo,dual_entry,← Matrix.transpose_mul,Matrix.transpose_apply]
  simp only [Matrix.mul_sum,Matrix.mul_smul]
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_smul,map_sum,map_smul,anti_exp,Finset.smul_sum,smul_smul]
  conv_lhs => rw [Finset.sum_comm]; enter [2,a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ring

theorem dual_compatible (hb : Fits b t) (hS : Function.Involutive S) {R : Action t K V}
    {A : Coaction (read b) V} (h : CompatibleActionCoaction R A) : CompatibleActionCoaction (dual b hb R) (dualCo b A) := by
  rw [CompatibleActionCoaction.conv_iff b hb] at h ⊢
  intro i j
  rw [left_dual,right_dual]
  have he := congrArg (flip b) (h j i)
  rw [flip_conv,flip_conv,flip_base _ hS] at he
  exact he.symm

end LeanK6.TraceBounds.Center

namespace LeanK6.Flag.TensorSlots.State
open LeanK6.Power.Half Matrix
open scoped Kronecker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : LeanK6.GroundField.Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {X V W B : Type} [Fintype X] [Fintype V] [Fintype W] [Fintype B]
    [DecidableEq X] [DecidableEq V] [DecidableEq W] [DecidableEq B]

def relabel (D : Action t K V) (e : V ≃ W) : Action t K W where
  mat h := Matrix.reindexAlgEquiv K K e (D.mat h)
  unit := by simp only [← map_smul,← map_sum,D.unit,map_one]
  mul a b := by simp only [← map_mul,D.mul,map_sum,map_smul]

def good (D : Action t K W) (C : Action t K B) (p : Matrix B W K) : Prop :=
  ∀ h, p * D.mat h = C.mat h * p

omit [DecidableEq ι] in
theorem good_relabel {D : Action t K V} {C : Action t K B}
    {p : Matrix B V K} (hp : good D C p) (e : V ≃ W) (q : Matrix B W K)
    (hq : ∀ b v, q b (e v) = p b v) : good (relabel D e) C q := by
  intro h
  ext b w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [Matrix.mul_apply,← e.sum_comp]
  simp only [relabel,coe_reindexAlgEquiv,reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,hq]
  rw [← Matrix.mul_apply,hp,Matrix.mul_apply,Matrix.mul_apply]
  simp_rw [hq]

omit [DecidableEq ι] in
def sumAction {I : Type} [Fintype I] [DecidableEq I] {M : I → Type}
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] (A : ∀ i, Action t K (M i)) :
    Action t K (Σ i, M i) where
  mat h := blockDiagonal' fun i => (A i).mat h
  unit := by
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases e : i = j
    · subst j
      have h := congrArg (fun z => z r s) (A i).unit
      simpa [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply] using h
    · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.blockDiagonal'_apply,e]
  mul a b := by
    rw [← Matrix.blockDiagonal'_mul]
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases e : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.smul_apply,(A i).mul]
    · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.blockDiagonal'_apply,e]

omit [DecidableEq ι] in
theorem good_sum {I : Type} [Fintype I] [DecidableEq I] {M : I → Type}
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] (A : ∀ i, Action t K (M i))
    (C : Action t K B) (q : Matrix B (Σ i, M i) K)
    (hq : ∀ i, good (A i) C (q.submatrix id (Sigma.mk i))) : good (sumAction A) C q := by
  intro h
  ext b ⟨i,r⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single i]
  · simpa only [Matrix.mul_apply,sumAction,Matrix.blockDiagonal'_apply_eq,Matrix.submatrix_apply,
      id_eq] using congrArg (fun z => z b r) (hq i h)
  · intro j hji
    simp [sumAction,Matrix.blockDiagonal'_apply,hji]

variable (hx : LeanK6.GroundField.Valid t x)
    (A : Action t K X) (C : Action t K B) (D : Action t K W)

/-- The map X ⊗ B → B, in the matrix convention of Companion. -/
def op (L : X → Matrix B B K) : Matrix B (X × B) K :=
  Matrix.of fun b v => L v.1 b v.2

theorem tensor {p : Matrix B W K} (hp : good D C p) :
    good (A.tensor hx D) (A.tensor hx C) ((1 : Matrix X X K) ⊗ₖ p) := by
  intro h
  unfold good at hp
  simp only [Action.tensor,combine_apply]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul,one_mul,mul_one,hp]

end LeanK6.Flag.TensorSlots.State

set_option maxHeartbeats 850000
namespace LeanK6.Flag.TensorSlots.State
open LeanK6.Power.Half Matrix Module
open LeanK6.TraceBounds.Center LeanK6.GroundField

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {X V W : Type} [Fintype X] [Fintype V] [Fintype W]
    [DecidableEq X] [DecidableEq V] [DecidableEq W]

def recode (A : Coaction x V) (e : V ≃ W) : Coaction x W where
  mat h := Matrix.reindexAlgEquiv K K e (A.mat h)
  counital := by simp only [← map_smul,← map_sum,A.counital,map_one]
  coassoc a b := by simp only [← map_mul,A.coassoc,map_sum,map_smul]

omit [DecidableEq ι] in
theorem yd_relabel {R : Action t K V} {A : Coaction x V} (h : CompatibleActionCoaction R A) (e : V ≃ W) :
    CompatibleActionCoaction (relabel R e) (recode A e) := by
  intro a c
  simp only [relabel,recode,← map_mul,← map_smul,← map_sum,h a c]

variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Type}
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

def sumCo (A : ∀ i, Coaction x (M i)) : Coaction x (Σ i, M i) where
  mat h := blockDiagonal' fun i => (A i).mat h
  counital := by
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases e : i = j
    · subst j
      have h := congrArg (fun z => z r s) (A i).counital
      simpa [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply] using h
    · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.blockDiagonal'_apply,e]
  coassoc a c := by
    rw [← Matrix.blockDiagonal'_mul]
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases e : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.smul_apply,(A i).coassoc]
    · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.blockDiagonal'_apply,e]

omit [DecidableEq ι] in
theorem yd_sum {R : ∀ i, Action t K (M i)} {A : ∀ i, Coaction x (M i)}
    (h : ∀ i, CompatibleActionCoaction (R i) (A i)) : CompatibleActionCoaction (sumAction R) (sumCo A) := by
  intro a c
  ext ⟨i,r⟩ ⟨j,s⟩
  by_cases e : i = j
  · subst j
    simpa only [sumAction,sumCo,← Matrix.blockDiagonal'_mul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.blockDiagonal'_apply_eq] using congrArg (fun z => z r s) (h i a c)
  · simp [sumAction,sumCo,← Matrix.blockDiagonal'_mul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.blockDiagonal'_apply,e]

def sumWord (d : I → Double.Letter.{0} t x) : Double.Letter.{0} t x where
  V := Σ j, (d j).V
  R := sumAction fun j => (d j).R
  A := sumCo fun j => (d j).A
  compatible := yd_sum fun j => (d j).compatible

variable (b : Basis ι K H) (hb : Fits b t)

def contra (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Double.Letter.{0} t (read b)) : Double.Letter.{0} t (read b) where
  V := P.V
  R := dual b hb P.R
  A := dualCo b P.A
  compatible := dual_compatible b hb hs P.compatible

end LeanK6.Flag.TensorSlots.State
