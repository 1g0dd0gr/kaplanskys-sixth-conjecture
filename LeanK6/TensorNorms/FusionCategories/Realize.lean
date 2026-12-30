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
public import LeanK6.TensorNorms.FusionNorms.Half
public import LeanK6.Algebra.Double.LiftBlocks
public import LeanK6.TensorNorms.Filtrations.Natural

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

section Realize
variable {V : Type} [Fintype V] [DecidableEq V]

def rep (R : Action t K V) : RepCat K H := ⟨V, Block.actionHom b hb R⟩

theorem rep_act (R : Action t K V) : toAct b hb (rep b hb R).ρ = R := by
  have h : (toAct b hb (rep b hb R).ρ).mat = R.mat := funext (Block.basis_entry b hb R)
  revert h
  generalize toAct b hb (rep b hb R).ρ = S
  cases R
  cases S
  exact fun e => by cases e; rfl

variable (X : Letter.{0} t (read b)) (U W : RepCat K H)

def swap : rep b hb X.R ⊗ U ≅ U ⊗ rep b hb X.R where
  hom := RepCat.ofMat (cross X.A (toAct b hb U.ρ)) (by
    apply (mem_arrows b hb (Rep.pair (rep b hb X.R).ρ U.ρ)
      (Rep.pair U.ρ (rep b hb X.R).ρ) _).mp
    rw [toAct_pair,toAct_pair,rep_act]
    exact intertwines (read_valid b hb) X.compatible _)
  inv := RepCat.ofMat (inverseCross X.A (toAct b hb U.ρ) (antipode (read b))) (by
    apply (mem_arrows b hb (Rep.pair U.ρ (rep b hb X.R).ρ)
      (Rep.pair (rep b hb X.R).ρ U.ρ) _).mp
    rw [toAct_pair,toAct_pair,rep_act]
    exact fun g => inverse_intertwines (read_valid b hb) X.compatible _ g (read_reverse b hb hs))
  hom_inv_id := RepCat.hom_ext (inverse_left X.A (toAct b hb U.ρ) (read_reverse b hb hs))
  inv_hom_id := RepCat.hom_ext (inverse_right X.A (toAct b hb U.ρ) (read_reverse b hb hs))

theorem cross_pair (d : U.V) (e : W.V) (y y' : X.V) (d' : U.V) (e' : W.V) :
    cross X.A (toAct b hb (Rep.pair U.ρ W.ρ)) ((d,e),y) (y',(d',e')) =
      ∑ z, cross X.A (toAct b hb W.ρ) (e,y) (z,e') *
        cross X.A (toAct b hb U.ρ) (d,z) (y',d') := by
  simp only [cross,Matrix.of_apply,toAct_mat,pair_basis,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.kronecker_apply,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ a, ∑ c, (∑ h, comul (read b) h a c * X.A.mat h y y') *
        (U.ρ (b a) d d' * W.ρ (b c) e e') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ a, ∑ c, ∑ z, (X.A.mat c y z * W.ρ (b c) e e') *
        (X.A.mat a z y' * U.ρ (b a) d d') := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      have h := congrFun (congrFun (X.A.coassoc a c) y) y'
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at h
      rw [← h,Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ c, (∑ a, ∑ z, (X.A.mat c y z * W.ρ (b c) e e') *
        (X.A.mat a z y' * U.ρ (b a) d d')) =
        ∑ z, ∑ a, (X.A.mat c y z * W.ρ (b c) e e') *
            (X.A.mat a z y' * U.ρ (b a) d d') from fun _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def half : HalfBraiding (rep b hb X.R) where
  β := swap b hb hs X
  naturality {U W} f := by
    have h := (mem_arrows b hb U.ρ W.ρ (RepCat.mat f)).mpr (RepCat.maps f)
    exact RepCat.hom_ext (natural_second (R := toAct b hb U.ρ) (R' := toAct b hb W.ρ)
      X.A (RepCat.mat f) h).symm
  monoidal U W := by
    apply RepCat.hom_ext
    ext ⟨⟨d,e⟩,y⟩ ⟨y',d',e'⟩
    refine (cross_pair b hb X U W d e y y' d' e').trans (Eq.symm ?_)
    change (Rep.shift K (Equiv.prodAssoc U.V W.V X.V).symm *
      ((1 : Matrix U.V U.V K) ⊗ₖ cross X.A (toAct b hb W.ρ)) *
      Rep.shift K (Equiv.prodAssoc U.V X.V W.V) *
      (cross X.A (toAct b hb U.ρ) ⊗ₖ (1 : Matrix W.V W.V K)) *
      Rep.shift K (Equiv.prodAssoc X.V U.V W.V).symm) ((d,e),y) (y',(d',e')) = _
    rw [Rep.mul_shift]
    simp only [Matrix.mul_assoc]
    rw [Rep.shift_mul,Matrix.mul_apply]
    simp only [Rep.shift_mul]
    simp [Fintype.sum_prod_type,Matrix.one_apply]

def center : Center (RepCat K H) := ⟨rep b hb X.R,half b hb hs X⟩

theorem center_co (i : ι) :
    (letterOf b hb (center b hb hs X)).A.mat i = X.A.mat i := by
  ext y z
  change ∑ j, (∑ a, X.A.mat a y z * (reg b).ρ (b a) i j) * (t.unitCoeff j : K) = _
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,reg_unit b hb,b.repr_self,Finsupp.single_apply]
  simp

def centerIso (X : Letter.{0} t (read b)) :
    LeanK6.Simple.Iso (letterOf b hb (center b hb hs X)) X where
  f := (1 : Matrix X.V X.V K)
  g := (1 : Matrix X.V X.V K)
  hf := ⟨fun i => by rw [Matrix.one_mul,Matrix.mul_one]; exact Block.basis_entry b hb X.R i,
    fun i => by rw [Matrix.one_mul,Matrix.mul_one]; exact center_co b hb hs X i⟩
  hg := ⟨fun i => by rw [Matrix.one_mul,Matrix.mul_one]; exact (Block.basis_entry b hb X.R i).symm,
    fun i => by rw [Matrix.one_mul,Matrix.mul_one]; exact (center_co b hb hs X i).symm⟩
  fg := Matrix.one_mul _
  gf := Matrix.one_mul _

end Realize

end LeanK6.Divisibility.General
