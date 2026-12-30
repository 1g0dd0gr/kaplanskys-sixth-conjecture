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

public import LeanK6.Algebra.Antipode.SimpleAction
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

/-!
# Concrete left H-actions, left coactions and the half-braiding

All indices of H use the same split Hopf structure table as the
ground-field reduction. For a left coaction δ(v) = Σ b_i ⊗ A_i v
the order of the matrix factors in coassociativity is reversed.
No bound on the entries of raw iterated tensor products is assumed.
-/
noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField
open scoped Kronecker
universe u v v'

variable {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : Table ι} {x : Slot ι → K}
  {V : Type v} {W : Type v'}

def combine (A : ι → Matrix V V K) (B : ι → Matrix W W K) :
    (ι → ι → K) →ₗ[K] Matrix (V × W) (V × W) K where
  toFun f := ∑ a, ∑ b, f a b • (A a ⊗ₖ B b)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

omit [DecidableEq ι] in
theorem combine_apply (A : ι → Matrix V V K) (B : ι → Matrix W W K) (f : ι → ι → K) :
    combine A B f = ∑ a, ∑ b, f a b • (A a ⊗ₖ B b) := rfl

omit [DecidableEq ι] in
theorem combine_pure (A : ι → Matrix V V K) (B : ι → Matrix W W K) (f g : ι → K) :
    combine A B (fun a b => f a * g b) =
      (∑ a, f a • A a) ⊗ₖ (∑ b, g b • B b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq ι] in
theorem combine_mul [Fintype V] [Fintype W]
    (A : ι → Matrix V V K) (B : ι → Matrix W W K) (f g : ι → ι → K) :
    combine A B f * combine A B g =
      ∑ a, ∑ b, ∑ c, ∑ d, (f a b * g c d) • ((A a * A c) ⊗ₖ (B b * B d)) := by
  simp only [combine_apply,Matrix.sum_mul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul,Matrix.mul_kronecker_mul]

omit [DecidableEq ι] in
private theorem swapPairs (f : ι → ι → ι → ι → K) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h : (∑ u : ι × ι, ∑ v : ι × ι, f u.1 u.2 v.1 v.2) =
      ∑ v : ι × ι, ∑ u : ι × ι, f u.1 u.2 v.1 v.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- A matrix representation of the algebra given by t. -/
structure Action (t : Table ι) (K : Type u) [Field K] (V : Type v)
    [Fintype V] [DecidableEq V] where
  mat : ι → Matrix V V K
  unit : ∑ i, (t.unitCoeff i : K) • mat i = 1
  mul : ∀ a b, mat a * mat b = ∑ c, (t.mulCoeff a b c : K) • mat c

/-- A left comodule of the coalgebra defined by x, in coordinates. -/
structure Coaction (x : Slot ι → K) (V : Type v) [Fintype V] [DecidableEq V] where
  mat : ι → Matrix V V K
  counital : ∑ i, counit x i • mat i = 1
  coassoc : ∀ a b, mat b * mat a = ∑ c, comul x c a b • mat c

def actionOnBlocks (K : Type u) [Field K] {n : ℕ} (d m : Fin n → ℕ) :
    Action (matrixTable d) K (LeanK6.LocalBridge.Coord d m) where
  mat := LeanK6.LocalBridge.rho K m
  unit := LeanK6.LocalBridge.rho_unit m
  mul := LeanK6.LocalBridge.rho_mul m

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def Action.tensor (hx : Valid t x) (A : Action t K V) (B : Action t K W) :
    Action t K (V × W) where
  mat h := combine A.mat B.mat (comul x h)
  unit := by
    have he : ∑ i, (t.unitCoeff i : K) • comul x i =
        fun a b => (t.unitCoeff a : K) * (t.unitCoeff b : K) := by
      funext a b
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact hx.1 a b
    simp only [← map_smul,← map_sum,he,combine_pure,A.unit,B.unit,one_kronecker_one]
  mul i j := by
    rw [combine_mul]
    simp_rw [A.mul,B.mul,← combine_pure,← map_smul,← map_sum]
    congr 1
    funext a b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hx.2.1 i j a b]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring

def Coaction.tensor (hx : Valid t x) (A : Coaction x V) (B : Coaction x W) :
    Coaction x (V × W) where
  mat h := combine A.mat B.mat (fun a b => (t.mulCoeff a b h : K))
  counital := by
    have he : (∑ i, counit x i • (fun a b => (t.mulCoeff a b i : K))) =
        fun a b => counit x a * counit x b := by
      funext a b
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← hx.2.2.2.1 a b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [← map_smul,← map_sum,he,combine_pure,A.counital,B.counital,one_kronecker_one]
  coassoc i j := by
    rw [combine_mul]
    simp_rw [A.coassoc,B.coassoc,← combine_pure,← map_smul,← map_sum]
    congr 1
    funext a b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [swapPairs]
    conv_lhs => enter [2,c]; rw [Finset.sum_comm]
    conv_rhs => enter [2,k]; rw [mul_comm]
    rw [hx.2.1 a b i j]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring

/-- A tensor word carries a coaction in every degree. The unit object is indexed by
`PUnit`. -/
structure CoWord (x : Slot ι → K) where
  Idx : Type v
  [fin : Fintype Idx]
  [dec : DecidableEq Idx]
  data : Coaction x Idx

attribute [instance] CoWord.fin CoWord.dec

def CoWord.tensor (hx : Valid t x) (U V : CoWord.{u,v} x) : CoWord.{u,v} x where
  Idx := U.Idx × V.Idx
  data := U.data.tensor hx V.data

def CoWord.empty (hx : Valid t x) : CoWord.{u,v} x where
  Idx := PUnit
  data :=
    { mat := fun i => (t.unitCoeff i : K) • (1 : Matrix PUnit PUnit K)
      counital := by
        simp_rw [smul_smul,← Finset.sum_smul]
        conv_lhs => enter [1,2,i]; rw [mul_comm]
        rw [hx.2.2.1,one_smul]
      coassoc := by
        intro a b
        simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,← Finset.sum_smul]
        conv_rhs => enter [1,2,i]; rw [mul_comm]
        rw [hx.1 a b,mul_comm] }

def cross (A : Coaction x V) (B : Action t K W) : Matrix (W × V) (V × W) K :=
  Matrix.of fun p q => ∑ h, A.mat h p.2 q.1 * B.mat h p.1 q.2

structure ActWord (t : Table ι) (K : Type u) [Field K] where
  Idx : Type v
  [fin : Fintype Idx]
  [dec : DecidableEq Idx]
  data : Action t K Idx

attribute [instance] ActWord.fin ActWord.dec

def ActWord.empty (hx : Valid t x) : ActWord.{u,v} t K where
  Idx := PUnit
  data :=
    { mat := fun i => counit x i • (1 : Matrix PUnit PUnit K)
      unit := by simp only [smul_smul,← Finset.sum_smul,hx.2.2.1,one_smul]
      mul := by
        intro i j
        simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,← Finset.sum_smul,
          hx.2.2.2.1]
        rw [mul_comm] }

def ActWord.tensor (hx : Valid t x) (A B : ActWord.{u,v} t K) : ActWord.{u,v} t K where
  Idx := A.Idx × B.Idx
  data := A.data.tensor hx B.data

def ActWord.word (hx : Valid t x) : List (ActWord.{u,v} t K) → ActWord.{u,v} t K
  | [] => empty hx
  | A :: as => tensor hx A (word hx as)

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {t : Table ι} {x : Slot ι → K}
  {V W V' W' Z Z' : Type*}

def swapped (A : Matrix V V' K) (B : Matrix W W' K) : Matrix (W × V) (V' × W') K :=
  Matrix.of fun p q => A p.2 q.1 * B p.1 q.2

theorem swap_left [Fintype V] [Fintype W] (P : Matrix Z V K) (Q : Matrix Z' W K)
    (A : Matrix V V' K) (B : Matrix W W' K) :
    (Q ⊗ₖ P) * swapped A B = swapped (P * A) (Q * B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [swapped,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.of_apply,Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem swap_right [Fintype V'] [Fintype W'] (A : Matrix V V' K) (B : Matrix W W' K)
    (P : Matrix V' Z K) (Q : Matrix W' Z' K) :
    swapped A B * (P ⊗ₖ Q) = swapped (A * P) (B * Q) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [swapped,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem sandwich (A : Coaction x V) (B : Action t K W) (P : Matrix V' V K)
    (Q : Matrix W' W K) (U : Matrix V Z K) (T : Matrix W Z' K) :
    (Q ⊗ₖ P) * cross A B * (U ⊗ₖ T) =
      ∑ h, swapped (P * A.mat h * U) (Q * B.mat h * T) := by
  have e : cross A B = ∑ h, swapped (A.mat h) (B.mat h) := by
    ext i j
    simp only [cross, Matrix.sum_apply, swapped, Matrix.of_apply]
  rw [e]
  simp only [Matrix.mul_sum,Matrix.sum_mul,swap_left,swap_right]

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {t : Table ι} {x : Slot ι → K}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Coefficients of δ(h₁v)_{−1} h₂ ⊗ δ(h₁v)₀ =
h₁ v_{−1} ⊗ h₂ v₀. No second argument occurs in this relation. -/
def CompatibleActionCoaction (R : Action t K V) (A : Coaction x V) : Prop :=
  ∀ h r, (∑ a, ∑ b, ∑ g, (comul x h a b * (t.mulCoeff g b r : K)) •
    (A.mat g * R.mat a)) =
    ∑ a, ∑ b, ∑ g, (comul x h a b * (t.mulCoeff a g r : K)) • (R.mat b * A.mat g)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem collect {J : Type*} [Fintype J] (P : J → Matrix V V K)
    (B : ι → Matrix W W K) (u : J → K) (v : J → ι → K) :
    (∑ i, u i • swapped (P i) (∑ j, v i j • B j)) =
      ∑ j, swapped (∑ i, (u i * v i j) • P i) (B j) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, swapped, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem cross_decompose (A : Coaction x V) (B : Action t K W) :
    cross A B = ∑ h, swapped (A.mat h) (B.mat h) := by
  ext i j
  simp only [cross, Matrix.sum_apply, swapped, Matrix.of_apply]

variable [DecidableEq ι]

/-- The concrete crossing is H-linear, in particular when B comes
from a tensor word. -/
theorem intertwines (hx : Valid t x) {A : Coaction x V} {R : Action t K V}
    (h : CompatibleActionCoaction R A) (B : Action t K W) (g : ι) :
    cross A B * (R.tensor hx B).mat g = (B.tensor hx R).mat g * cross A B := by
  have e := collect
    (fun z : ι × ι × ι => A.mat z.2.2 * R.mat z.1) B.mat
    (fun z => comul x g z.1 z.2.1) (fun z j => (t.mulCoeff z.2.2 z.2.1 j : K))
  have e' := collect
    (fun z : ι × ι × ι => R.mat z.2.1 * A.mat z.2.2) B.mat
    (fun z => comul x g z.1 z.2.1) (fun z j => (t.mulCoeff z.1 z.2.2 j : K))
  simp only [Fintype.sum_prod_type,← B.mul,h g] at e e'
  simp only [Action.tensor,combine_apply]
  conv_lhs => simp only [Matrix.mul_sum,Matrix.mul_smul]
  conv_rhs => simp only [Matrix.sum_mul,Matrix.smul_mul]
  rw [cross_decompose]
  simp only [Matrix.sum_mul,Matrix.mul_sum,swap_left,swap_right,Finset.smul_sum]
  exact e.trans e'.symm

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {t : Table ι} {x : Slot ι → K}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def ReverseLaw (t : Table ι) (x : Slot ι → K) (s : ι → ι → K) : Prop :=
  ∀ k a, ∑ g, ∑ h, ∑ b, comul x k h g * (s g b * (t.mulCoeff b h a : K)) =
    counit x k * (t.unitCoeff a : K)

def rev (B : Action t K W) (s : ι → ι → K) (h : ι) :=
  ∑ a, s h a • B.mat a

theorem cancel (B : Action t K W) {s : ι → ι → K} (hs : ReverseLaw t x s) (k : ι) :
    ∑ g, ∑ h, comul x k h g • (rev B s g * B.mat h) =
      counit x k • (1 : Matrix W W K) := by
  unfold ReverseLaw at hs
  conv_rhs => rw [← B.unit]
  simp only [rev, Matrix.sum_mul, Matrix.smul_mul, B.mul,Finset.smul_sum,smul_smul]
  conv_lhs => enter [2,g,2,h]; rw [Finset.sum_comm]
  conv_lhs => enter [2,g]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hs]

omit [DecidableEq V] [DecidableEq W] in
theorem swap_pair (A : Matrix W W K) (B C : Matrix V V K) (D : Matrix W W K) :
    swapped A B * swapped C D = (B * C) ⊗ₖ (A * D) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.mul_apply, swapped, Matrix.of_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

def inverseCross (A : Coaction x V) (B : Action t K W) (s : ι → ι → K) :=
  ∑ g, swapped (rev B s g) (A.mat g)

theorem inverse_left (A : Coaction x V) (B : Action t K W) {s : ι → ι → K}
    (hs : ReverseLaw t x s) :
    inverseCross A B s * cross A B = 1 := by
  have e : cross A B = ∑ h, swapped (A.mat h) (B.mat h) := by
    ext i j
    simp only [cross, Matrix.sum_apply, swapped, Matrix.of_apply]
  rw [e]
  simp only [inverseCross, Matrix.sum_mul]
  simp only [Matrix.mul_sum, swap_pair, A.coassoc]
  calc
    _ = ∑ k, A.mat k ⊗ₖ (∑ g, ∑ h, comul x k h g • (rev B s g * B.mat h)) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2,g]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      ring
    _ = (∑ k, counit x k • A.mat k) ⊗ₖ (1 : Matrix W W K) := by
      simp_rw [cancel B hs]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [A.counital,Matrix.one_kronecker_one]

theorem inverse_right (A : Coaction x V) (B : Action t K W) {s : ι → ι → K}
    (hs : ReverseLaw t x s) : cross A B * inverseCross A B s = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm V W)).mp (inverse_left A B hs)


variable {I J : Type*} [Fintype I] [Fintype J]

theorem inverse_intertwines [DecidableEq ι] (hx : Valid t x)
    {A : Coaction x V} {R : Action t K V} (h : CompatibleActionCoaction R A) (B : Action t K W) (g : ι)
    {s : ι → ι → K} (hs : ReverseLaw t x s) :
    inverseCross A B s * (B.tensor hx R).mat g = (R.tensor hx B).mat g * inverseCross A B s := by
  have e := congrArg (fun M => inverseCross A B s * M * inverseCross A B s)
    (intertwines hx h B g)
  rw [← Matrix.mul_assoc, inverse_left A B hs, Matrix.one_mul,
    Matrix.mul_assoc (inverseCross A B s),
    Matrix.mul_assoc (B.tensor hx R |>.mat g),inverse_right A B hs,
    Matrix.mul_one] at e
  exact e.symm

end LeanK6.Power.Half
