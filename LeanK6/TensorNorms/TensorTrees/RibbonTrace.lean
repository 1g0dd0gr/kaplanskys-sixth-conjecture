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
public import LeanK6.TensorNorms.SimpleObjects.MarkedTwist
public import LeanK6.TensorNorms.TensorTrees.Units
public import LeanK6.TensorNorms.TensorTrees.Braids
public import LeanK6.TensorNorms.TensorTrees.Associators
public import LeanK6.TensorNorms.TensorTrees.Tensor
public import LeanK6.TensorNorms.TensorTrees.Pairing

@[expose] public section
noncomputable section

namespace LeanK6
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Tree LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open LeanK6.Simple LeanK6.IntegralTensors Filter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

namespace Tree.WordRoute

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S}
    {P : Setup hb hs L D F} {x : D.Entry F → K}
local notation "X" => W.obj hs L hb

theorem Evaluates.part_coeff {u v : W S} {A : WordRoute D F (K := K) u v}
    {M : Matrix (X v).V (X u).V K} (h : Evaluates P A x M)
    (a : S) (i : WordIx D F v a) (j : WordIx D F u a) (z : (L a).V) :
    (P.atWord u).part (P.atWord v) M a i j z z = A.coeff x a i j := by
  rw [Frame.part,Matrix.mul_assoc,h]
  simp only [Matrix.mul_sum,Matrix.mul_smul,(P.atWord v).dual,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
    mul_one]

open LeanK6.Closure
open scoped Kronecker

theorem Evaluates.scalar_coeff {u : W S} {A : WordRoute D F (K := K) u u}
    {M : Matrix (X u).V (X u).V K} {z : K} (h : Evaluates P A x M) (hm : M = z • 1) :
    A.coeff x = fun _ => z • 1 := by
  let B : WordRoute D F (K := K) u u := ⟨fun _ _ => z • 1,fun _ => reg_matrix _⟩
  funext e
  apply h.eq_coeff (B := B)
  intro a i
  simp [B,hm,Matrix.smul_mul,Matrix.one_apply,ite_smul]

variable {A : Type} [Fintype A] [DecidableEq A] (C : Matrix (A × A) (A × A) K)

theorem twistMatrix_entry (i j : A) :
    twistMatrix C i j = (Duality.cap K A * C) () (j,i) := by
  unfold twistMatrix
  rw [perm_mul_entry, ← Matrix.mul_assoc _ _ (perm K (Equiv.prodPUnit A).symm),
    ← Matrix.mul_assoc _ _ (perm K (Equiv.prodPUnit A).symm), mul_perm_entry, Matrix.mul_apply]
  simp only [perm_mul_entry]
  simp [Fintype.sum_prod_type,Matrix.one_apply,Duality.cup,Duality.cap]

theorem trace_twistMatrix :
    Duality.cap K A * C * Duality.cup K A = Matrix.trace (twistMatrix C) •
      (1 : Matrix Unit Unit K) := by
  ext i j
  cases i
  cases j
  rw [Matrix.mul_apply]
  simp [Matrix.trace,twistMatrix_entry,Fintype.sum_prod_type,Duality.cup,Duality.cap,Matrix.one_apply]

theorem twistMatrix_ne {C' : Matrix (A × A) (A × A) K} (h : C * C' = 1) (i : A) :
    twistMatrix C ≠ 0 := by
  intro ht
  have he : Duality.cap K A * C = 0 := by
    ext z ⟨j,k⟩
    cases z
    rw [← twistMatrix_entry,ht]
    rfl
  have hcap := congrArg (fun M => M * C') he
  simp only [Matrix.mul_assoc,h,Matrix.mul_one,Matrix.zero_mul] at hcap
  have := congrArg (fun M => M () (i,i)) hcap
  simp [Duality.cap] at this

theorem trace_twist_part (P : Setup hb hs L D F) (i : (L D.unit).V) :
    (P.atWord .unit).part (P.atWord .unit)
      (Duality.cap K A * C * Duality.cup K A) D.unit ⟨rfl⟩ ⟨rfl⟩ i i =
        Matrix.trace (twistMatrix C) := by
  rw [trace_twistMatrix,Frame.part,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    (P.atWord .unit).dual]
  simp

end Tree.WordRoute

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J))}
    {L : S → Letter.{0} t (read b)} {L' : S → Letter.{0} t (read c)}
    {D : Shape S} {F : Rules S}

local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Tree.Bridge
open Tree.WordRoute

variable (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc

theorem twist (u : W S) : R.Rel u u
    (fun _ => twistMatrix (A := (X u).V) (cross (X u).A (X u.dual).R))
    (twistMatrix (A := (Y u).V) (cross (Y u).A (Y u.dual).R)) :=
  (R.lunit u).comp ((((R.capLeft u).comp (R.braid u u.dual)).tensor (R.ident u)).comp
    ((R.assocInv u u.dual u).comp (((R.ident u).tensor (R.cup u)).comp (R.runitInv u))))

theorem twist_coeff (u : W S) (a : S) (i j : WordIx D F u a) :
    Lim (fun n => (WordRoute.twist D F u).coeff (R.x n) a i j)
      ((WordRoute.twist D F u).coeff R.y a i j) := by
  let z := Decomp.point (R.stage 0).family a
  let w := Decomp.point R.limit.family a
  have h := ((R.twist u).parts a i j).coeff z w
  exact h.congr (Eventually.of_forall fun n => (eval_twist (R.finite n) u).part_coeff a i j z)
    ((eval_twist R.infinite u).part_coeff a i j w)

theorem twist_scalar_limit (a : S) :
    ∃ z : kˣ,
      (∀ n, (WordRoute.twist D F (.atom a)).coeff (R.x n) = fun _ => (z : k) • 1) ∧
      (WordRoute.twist D F (.atom a)).coeff R.y = (fun _ => base k (z : k) • 1) ∧
      twistMatrix (A := (X (.atom a)).V) (cross (X (.atom a)).A (X (W.atom a).dual).R) =
        (z : k) • 1 ∧
      twistMatrix (A := (Y (.atom a)).V) (cross (Y (.atom a)).A (Y (W.atom a).dual).R) =
        base k (z : k) • 1 := by
  obtain ⟨z,hz⟩ := (R.stage 0).family.schur a _ ((R.twist (.atom a)).mem 0)
  obtain ⟨w,hw⟩ := R.limit.family.schur a _ ((R.twist (.atom a)).mem')
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_smul] at hz
    exact twistMatrix_ne _ (inverse_right _ _ (read_reverse b hb hs))
      (Decomp.point (R.stage 0).family a) hz
  have hx (n : ℕ) := (eval_twist (R.finite n) (.atom a)).scalar_coeff hz
  have hy := (eval_twist R.infinite (.atom a)).scalar_coeff hw
  have h := R.twist_coeff (.atom a) a ⟨rfl⟩ ⟨rfl⟩
  simp only [hx,hy,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at h
  have he : w = base k z := h.unique (Lim.const z)
  subst w
  exact ⟨Units.mk0 z hn,hx,hy,hz,hw⟩

include R in
theorem trace_twist (u : W S) :
    Lim (fun _ => Matrix.trace
      (twistMatrix (A := (X u).V) (cross (X u).A (X u.dual).R)))
      (Matrix.trace (twistMatrix (A := (Y u).V) (cross (Y u).A (Y u.dual).R))) := by
  have q := ((R.capLeft u).comp (R.braid u u.dual)).comp (R.cupLeft u)
  let z := Decomp.point (R.stage 0).family D.unit
  let w := Decomp.point R.limit.family D.unit
  have h := (q.parts D.unit ⟨rfl⟩ ⟨rfl⟩).coeff z w
  exact h.congr (Eventually.of_forall fun n => trace_twist_part _ (R.stage n) z)
    (trace_twist_part _ R.limit w)

end Tree.Bridge

end LeanK6
end
