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
public import LeanK6.TensorNorms.WordNorms.Central

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module
open scoped TensorProduct Kronecker Matrix
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField
open LeanK6.TraceBounds.Center

theorem letter_ext {K J : Type} [Field K] [Fintype J] {t : Table J} {x : Slot J → K}
    {U V : Letter.{0} t x} (hv : U.V = V.V)
    (hR : HEq U.R.mat V.R.mat) (hA : HEq U.A.mat V.A.mat) : U = V := by
  rcases U with @⟨u,fu,du,R,A,hU⟩
  rcases V with @⟨v,fv,dv,S,B,hV⟩
  change u = v at hv
  subst v
  have ef : fu = fv := Subsingleton.elim _ _
  subst fv
  have ed : du = dv := Subsingleton.elim _ _
  subst dv
  have eR : R = S := by
    rcases R with ⟨R,_,_⟩; rcases S with ⟨S,_,_⟩
    have q : R = S := eq_of_heq hR
    subst S
    rfl
  subst S
  have eA : A = B := by
    rcases A with ⟨A,_,_⟩; rcases B with ⟨B,_,_⟩
    have q : A = B := eq_of_heq hA
    subst B
    rfl
  subst B
  rfl

variable {ι κ K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι K H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_index2 {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    (∑ i, ∑ j, F (e.symm i) (e.symm j)) = ∑ i, ∑ j, F i j :=
  Eq.trans (Finset.sum_congr rfl (fun i _ => sum_index e (F (e.symm i))))
    (sum_index e (fun i => ∑ j, F i j))

theorem letter_tensor (U V : Letter.{0} t (read b)) :
    letter hb e hb' (Letter.tensor b hb (read_valid b hb) U V) =
      Letter.tensor (b.reindex e) hb' (read_valid (b.reindex e) hb')
        (letter hb e hb' U) (letter hb e hb' V) := by
  refine letter_ext ?_ ?_ ?_
  · rfl
  all_goals apply heq_of_eq; funext i
  · change (U.R.tensor (read_valid b hb) V.R).mat (e.symm i) = _
    simp only [Letter.tensor,Action.tensor,combine_apply,comul_index e,mat_R]
    exact (sum_index2 e (fun a c => comul (read b) (e.symm i) a c •
      (U.R.mat a ⊗ₖ V.R.mat c))).symm
  · change (U.A.tensor (read_valid b hb) V.A).mat (e.symm i) = _
    simp only [Letter.tensor,Coaction.tensor,combine_apply,mul_index hb e hb',mat_A]
    exact (sum_index2 e (fun a c => (t.mulCoeff a c (e.symm i) : K) •
      (U.A.mat a ⊗ₖ V.A.mat c))).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem letter_sum {n : ℕ} (U : Fin n → Letter.{0} t (read b)) :
    letter hb e hb' (LeanK6.Flag.TensorSlots.State.sumWord U) =
      LeanK6.Flag.TensorSlots.State.sumWord (fun i => letter hb e hb' (U i)) := by
  refine letter_ext ?_ ?_ ?_
  · rfl
  all_goals exact HEq.rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem letter_dual (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (U : Letter.{0} t (read b)) :
    letter hb e hb' (LeanK6.Flag.TensorSlots.State.contra b hb hs U) =
      LeanK6.Flag.TensorSlots.State.contra (b.reindex e) hb' hs (letter hb e hb' U) := by
  refine letter_ext ?_ ?_ ?_
  · rfl
  all_goals apply heq_of_eq; funext i
  · change (dual b hb U.R).mat (e.symm i) =
      (dual (b.reindex e) hb' (action hb e hb' U.R)).mat i
    simp only [dual_entry,anti_index e,action]
    exact congrArg Matrix.transpose (sum_index e (fun j =>
      antipode (read b) (e.symm i) j • U.R.mat j)).symm
  · change (dualCo b U.A).mat (e.symm i) =
      (dualCo (b.reindex e) (coaction e U.A)).mat i
    simp only [dualCo,anti_index e,coaction]
    exact congrArg Matrix.transpose (sum_index e (fun j =>
      antipode (read b) j (e.symm i) • U.A.mat j)).symm

theorem letter_unit :
    letter hb e hb' (Letter.empty b hb (read_valid b hb)) =
      Letter.empty (b.reindex e) hb' (read_valid (b.reindex e) hb') := by
  refine letter_ext ?_ ?_ ?_
  · rfl
  all_goals apply heq_of_eq; funext i
  · simp only [mat_R,Letter.empty,ActWord.empty,counit_index e]
  · simp only [mat_A,Letter.empty,CoWord.empty,unit_index hb e hb']



end LeanK6.Power.Half.Double.Index
