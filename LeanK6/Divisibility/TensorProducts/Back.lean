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

public import LeanK6.Divisibility.TensorProducts.Index

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Surjectivity of reindexing on letters
-/
noncomputable section
open Module
open scoped TensorProduct Kronecker
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField
variable {ι κ K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [Fintype κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι K H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')

set_option maxHeartbeats 490000
set_option maxRecDepth 5400

variable {V : Type} [Fintype V] [DecidableEq V]

include hb hb' in
def backward (A : Action t' K V) : Action t K V where
  mat i := A.mat (e i)
  unit := by
    rw [← sum_index e (fun i => (t.unitCoeff i : K) • A.mat (e i))]
    simp only [Equiv.apply_symm_apply,← unit_index hb e hb',A.unit]
  mul i j := by
    rw [← sum_index e (fun r => (t.mulCoeff i j r : K) • A.mat (e r)),A.mul]
    simp only [mul_index hb e hb',Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def cobackward (A : Coaction (read (b.reindex e)) V) : Coaction (read b) V where
  mat i := A.mat (e i)
  counital := by
    rw [← sum_index e (fun i => counit (read b) i • A.mat (e i))]
    simp only [Equiv.apply_symm_apply,← counit_index e,A.counital]
  coassoc i j := by
    rw [← sum_index e (fun r => comul (read b) r i j • A.mat (e r)),A.coassoc]
    simp only [comul_index e,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem cocompatible {A : Action t' K V} {B : Coaction (read (b.reindex e)) V} (h : CompatibleActionCoaction A B) :
    CompatibleActionCoaction (backward hb e hb' A) (cobackward e B) := by
  intro x y
  have h1 := sum_index3 e (fun a r g =>
    (comul (read b) x a r * (t.mulCoeff g r y : K)) • (B.mat (e g) * A.mat (e a)))
  have h2 := sum_index3 e (fun a r g =>
    (comul (read b) x a r * (t.mulCoeff a g y : K)) • (A.mat (e r) * B.mat (e g)))
  refine h1.symm.trans (Eq.trans ?_ h2)
  simpa only [comul_index e,mul_index hb e hb',Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    using h (e x) (e y)

def prior (U : Letter.{0} t' (read (b.reindex e))) : Letter.{0} t (read b) where
  V := U.V
  R := backward hb e hb' U.R
  A := cobackward e U.A
  compatible := cocompatible hb e hb' U.compatible

theorem letter_surjective : Function.Surjective (letter hb e hb') := by
  rintro ⟨W,A,B,h⟩
  refine ⟨prior hb e hb' ⟨W,A,B,h⟩,?_⟩
  have hA : action hb e hb' (backward hb e hb' A) = A := by
    cases A
    simp only [action,backward,Equiv.apply_symm_apply]
  have hB : coaction e (cobackward e B) = B := by
    cases B
    simp only [coaction,cobackward,Equiv.apply_symm_apply]
  simp only [letter,prior,hA,hB]

end LeanK6.Power.Half.Double.Index
