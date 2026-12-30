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

public import LeanK6.TensorNorms.Filtrations.Tag
public import LeanK6.TensorNorms.Filtrations.Cover
public import LeanK6.Algebra.Double.Faithful
public import LeanK6.Divisibility.TensorProducts.Trace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module Matrix
open LeanK6.Ultra
open LeanK6.Flag.TensorSlots.Regular.Cover (onto onto_good point point_unit)
open LeanK6.Power.Half.Double.Faithful
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace Curtain

variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {t : Table ι} [Ring H] [HopfAlgebra K H]
  (b : Basis ι K H) (hb : Fits b t)
  {B : Type} [Fintype B] [DecidableEq B] (C : Action t K B)

def orbitRaw {K' : Type} [Field K'] {ι' B' : Type} [Fintype ι'] [Fintype B']
    [DecidableEq B'] {T : Table ι'} (D : Action T K' B') (v : B' → K') : Matrix B' ι' K' :=
  Matrix.of fun (i : B') (j : ι') => Matrix.mulVec (D.mat j) v i

theorem orbit_good (v : B → K) : LeanK6.Flag.TensorSlots.State.good (L b hb) C (orbitRaw C v) := by
  intro i
  ext a j
  have hh := congrFun (congrArg (fun M => M *ᵥ v) (C.mul i j)) a
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← Matrix.mulVec_mulVec] at hh
  change _ = (C.mat i *ᵥ (C.mat j *ᵥ v)) a
  rw [hh,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [L,action,LinearMap.toMatrix_apply]
  change (C.mat k *ᵥ v) a * b.coord k (b i * b j) = _
  rw [hb.2,mul_comm]

def column (v : B → K) : Matrix B (ι × ι) K := orbitRaw C v * onto b

theorem column_good (v : B → K) :
    LeanK6.Flag.TensorSlots.State.good (letter b hb).R C (column b C v) := by
  intro i
  rw [column,Matrix.mul_assoc,onto_good b hb i,← Matrix.mul_assoc,orbit_good b hb C v i,
    Matrix.mul_assoc]

include hb in
theorem column_point (v : B → K) : column b C v *ᵥ point t K = v := by
  rw [column,← Matrix.mulVec_mulVec,point_unit b hb]
  have h := congrArg (fun M => M *ᵥ v) C.unit
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  refine Eq.trans ?_ h
  ext i
  rw [Matrix.mulVec,dotProduct]
  simp only [orbitRaw,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def coverObj (m : ℕ) : Letter.{0} t (read b) :=
  LeanK6.Flag.TensorSlots.State.sumWord (fun _ : Fin m => Double.Faithful.letter b hb)

variable {m : ℕ} (e : Fin m ≃ B)

def projection : Matrix B (Σ _ : Fin m, ι × ι) K :=
  Matrix.of fun r i => column b C (Pi.single (e i.1) 1) r i.2

def sectionRaw : Matrix (Σ _ : Fin m, ι × ι) B K :=
  Matrix.of fun i c => if e i.1 = c then point t K i.2 else 0

theorem projection_good : LeanK6.Flag.TensorSlots.State.good (coverObj b hb m).R C (projection b C e) := by
  exact LeanK6.Flag.TensorSlots.State.good_sum (fun _ : Fin m => (letter b hb).R) C (projection b C e)
    (fun i => column_good b hb C (Pi.single (e i) 1))

include hb in
theorem projection_sec : projection b C e * sectionRaw (K:=K) (ι:=ι) (t:=t) e = 1 := by
  ext r c
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  change (∑ i, ∑ j, column b C (Pi.single (e i) 1) r j *
    (if e i = c then point t K j else 0)) = (1 : Matrix B B K) r c
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero]
  change (∑ i, if e i = c then (column b C (Pi.single (e i) 1) *ᵥ point t K) r else 0) = _
  simp only [column_point b hb C]
  rw [← Equiv.sum_comp e.symm]
  simp [Pi.single_apply, Matrix.one_apply]


end Curtain
end LeanK6.TraceBounds.Stage
