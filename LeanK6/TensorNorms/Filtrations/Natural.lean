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

public import LeanK6.TensorNorms.Filtrations.Action

@[expose] public section

/-! # Naturality and intertwiners of the concrete half-braiding

The second leg accepts every H-linear map. The first leg accepts comodule maps.
-/

noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField
open scoped Kronecker

variable {K ι : Type*} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
  {V W U Z : Type*} [Fintype V] [Fintype W] [Fintype U] [Fintype Z]
  [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq Z]

private theorem crossSum (C : Coaction x V) (D : Action t K W) :
    cross C D = ∑ i, swapped (C.mat i) (D.mat i) := by
  ext a b
  simp only [cross,Matrix.sum_apply,swapped,Matrix.of_apply]

theorem natural_two {A : Coaction x V} {A' : Coaction x U}
    {R : Action t K W} {R' : Action t K Z}
    (p : Matrix U V K) (q : Matrix Z W K)
    (hp : ∀ i, p * A.mat i = A'.mat i * p)
    (hq : ∀ i, q * R.mat i = R'.mat i * q) :
    (q ⊗ₖ p) * cross A R = cross A' R' * (p ⊗ₖ q) := by
  rw [crossSum A R,crossSum A' R']
  simp only [Matrix.mul_sum,Matrix.sum_mul,swap_left,swap_right,hp,hq]

theorem natural_second (A : Coaction x V) {R : Action t K W} {R' : Action t K Z}
    (q : Matrix Z W K) (hq : ∀ i, q * R.mat i = R'.mat i * q) :
    (q ⊗ₖ (1 : Matrix V V K)) * cross A R = cross A R' * ((1 : Matrix V V K) ⊗ₖ q) :=
  natural_two _ _ (fun i => by rw [Matrix.one_mul,Matrix.mul_one]) hq

theorem inverse_natural {A : Coaction x V} {A' : Coaction x U}
    {R : Action t K W} {R' : Action t K Z}
    {s : ι → ι → K} (hs : ReverseLaw t x s)
    (p : Matrix U V K) (q : Matrix Z W K)
    (hp : ∀ i, p * A.mat i = A'.mat i * p)
    (hq : ∀ i, q * R.mat i = R'.mat i * q) :
    (p ⊗ₖ q) * inverseCross A R s = inverseCross A' R' s * (q ⊗ₖ p) := by
  have e := congrArg (fun m => inverseCross A' R' s * m * inverseCross A R s)
    (natural_two p q hp hq)
  rw [Matrix.mul_assoc,Matrix.mul_assoc (q ⊗ₖ p),inverse_right A R hs,Matrix.mul_one,
    ← Matrix.mul_assoc (inverseCross A' R' s),inverse_left A' R' hs,Matrix.one_mul] at e
  exact e.symm

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Matrix Module LeanK6.GroundField
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {t : Table ι} {x : Slot ι → K}
    {U V W Z : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]

def arrows (A : Action t K V) (B : Action t K W) : Submodule K (Matrix W V K) where
  carrier := {f | ∀ j, f * A.mat j = B.mat j * f}
  add_mem' := by
    intro f g hf hg j
    rw [Matrix.add_mul,Matrix.mul_add,hf,hg]
  zero_mem' := fun j => by rw [Matrix.zero_mul,Matrix.mul_zero]
  smul_mem' := by
    intro c f hf j
    rw [Matrix.smul_mul,Matrix.mul_smul,hf]

namespace arrows
variable {A : Action t K U} {B : Action t K V} {C : Action t K W} {D : Action t K Z}

theorem ident (B : Action t K V) : (1 : Matrix V V K) ∈ arrows B B :=
  fun j => by rw [Matrix.one_mul,Matrix.mul_one]

theorem comp {g : Matrix W V K} {f : Matrix V U K}
    (hg : g ∈ arrows B C) (hf : f ∈ arrows A B) : g * f ∈ arrows A C := by
  intro j
  rw [Matrix.mul_assoc,hf j,← Matrix.mul_assoc,hg j,Matrix.mul_assoc]

theorem tensor [DecidableEq ι] (hx : Valid t x) {g : Matrix Z W K} {f : Matrix V U K}
    (hf : f ∈ arrows A B) (hg : g ∈ arrows C D) :
    f ⊗ₖ g ∈ arrows (A.tensor hx C) (B.tensor hx D) := by
  intro j
  simp only [Action.tensor,combine_apply,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul,hf _,hg _]

end arrows
end LeanK6.Power.Half

namespace LeanK6.Power.Half.Duality
open Matrix LeanK6.GroundField
open scoped Kronecker
universe v
variable {K ι J : Type*} [Field K] [Fintype ι] [Fintype J]
  {t : Table ι} {x : Slot ι → K} {T : Table J} {z : Slot J → K}
  {V : Type v} [Fintype V] [DecidableEq V]

def transposeDual (U : Action t K V) (x : Slot ι → K) (i : ι) :=
  (rev U (antipode x) i)ᵀ

def cap (K : Type*) [Field K] (V : Type*) [DecidableEq V] : Matrix Unit (V × V) K :=
  Matrix.of fun _ p => (1 : Matrix V V K) p.1 p.2

def cup (K : Type*) [Field K] (V : Type*) [DecidableEq V] : Matrix (V × V) Unit K :=
  (cap K V)ᵀ

private theorem cap_entry (P Q : Matrix V V K) (a : Unit) (b : V × V) :
    (cap K V * (Pᵀ ⊗ₖ Q)) a b = (P * Q) b.1 b.2 := by
  simp [cap,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

private theorem cup_entry (P Q : Matrix V V K) (a : V × V) (b : Unit) :
    ((P ⊗ₖ Qᵀ) * cup K V) a b = (P * Q) a.1 a.2 := by
  simp [cup,cap,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

variable [DecidableEq ι]
theorem cancelL (hx : Valid t x) (U : Action t K V) (k : ι) :
    ∑ a, ∑ c, comul x k a c • (rev U (antipode x) a * U.mat c) =
      counit x k • (1 : Matrix V V K) := by
  conv_rhs => rw [← U.unit]
  simp only [rev,Matrix.sum_mul,Matrix.smul_mul,U.mul,Finset.smul_sum,smul_smul,← mul_assoc]
  conv_lhs => enter [2,g,2,h]; rw [Finset.sum_comm]
  conv_lhs => enter [2,g]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hx.2.2.2.2.2.2.2.1]

theorem cancelR (hx : Valid t x) (U : Action t K V) (k : ι) :
    ∑ a, ∑ c, comul x k a c • (U.mat a * rev U (antipode x) c) =
      counit x k • (1 : Matrix V V K) := by
  conv_rhs => rw [← U.unit]
  simp only [rev,Matrix.mul_sum,Matrix.mul_smul,U.mul,Finset.smul_sum,smul_smul,← mul_assoc]
  conv_lhs => enter [2,g,2,h]; rw [Finset.sum_comm]
  conv_lhs => enter [2,g]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hx.2.2.2.2.2.2.2.2]

theorem evaluation (hx : Valid t x) (U : Action t K V) (i : ι) :
    cap K V * combine (transposeDual U x) U.mat (comul x i) = counit x i • cap K V := by
  ext a b
  have h := congrArg (fun M : Matrix V V K => M b.1 b.2) (cancelL hx U i)
  simp only [Matrix.sum_apply,Matrix.smul_apply] at h
  simp only [combine_apply,transposeDual,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,
    Matrix.smul_apply,cap_entry]
  exact h

theorem coevaluation (hx : Valid t x) (U : Action t K V) (i : ι) :
    combine U.mat (transposeDual U x) (comul x i) * cup K V = counit x i • cup K V := by
  ext a b
  have h := congrArg (fun M : Matrix V V K => M a.1 a.2) (cancelR hx U i)
  simp only [Matrix.sum_apply,Matrix.smul_apply] at h
  simp only [combine_apply,transposeDual,Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,cup_entry]
  exact h

end LeanK6.Power.Half.Duality
