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

public import LeanK6.InvariantTensors.FusionRules.Trivalent
public import LeanK6.InvariantTensors.FusionRules.Triple

/-! # The two bracketings of a triple of simples -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix
open scoped Kronecker

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

/-- Both families of trees are written on the right-associated tensor product. -/
def L (a b c d : S) (i : F.Left a b c d) : Matrix (V a × V b × V c) (V d) k :=
  ((T.u a b i.1 i.2.1 ⊗ₖ (1 : Matrix (V c) (V c) k)) * T.u i.1 c d i.2.2).submatrix
    (Equiv.prodAssoc (V a) (V b) (V c)).symm id

def Q (a b c d : S) (i : F.Left a b c d) : Matrix (V d) (V a × V b × V c) k :=
  (T.p i.1 c d i.2.2 * (T.p a b i.1 i.2.1 ⊗ₖ (1 : Matrix (V c) (V c) k))).submatrix
    id (Equiv.prodAssoc (V a) (V b) (V c)).symm

def R (a b c d : S) (i : F.Right a b c d) : Matrix (V a × V b × V c) (V d) k :=
  ((1 : Matrix (V a) (V a) k) ⊗ₖ T.u b c i.1 i.2.1) * T.u a i.1 d i.2.2

def P (a b c d : S) (i : F.Right a b c d) : Matrix (V d) (V a × V b × V c) k :=
  T.p a i.1 d i.2.2 * ((1 : Matrix (V a) (V a) k) ⊗ₖ T.p b c i.1 i.2.1)

theorem Ldual (a b c d : S) (i j : F.Left a b c d) :
    T.Q a b c d i * T.L a b c d j = if i = j then 1 else 0 := by
  obtain ⟨e,u,r⟩ := i
  obtain ⟨f,v,s⟩ := j
  simp only [L,Q,submatrix_mul_equiv,submatrix_id_id]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← mul_kronecker_mul,Matrix.one_mul]
  by_cases h : e = f
  · subst f
    rw [T.dual]
    by_cases hu : u = v
    · subst v
      simp [T.dual]
    · simp [hu]
  · have hn : (⟨e,u,r⟩ : F.Left a b c d) ≠ ⟨f,v,s⟩ := fun h' => h (congrArg Sigma.fst h')
    rw [ite_eq_right hn,T.disjoint _ _ _ _ h,zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]

theorem Rdual (a b c d : S) (i j : F.Right a b c d) :
    T.P a b c d i * T.R a b c d j = if i = j then 1 else 0 := by
  obtain ⟨e,u,r⟩ := i
  obtain ⟨f,v,s⟩ := j
  simp only [P,R]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← mul_kronecker_mul,Matrix.one_mul]
  by_cases h : e = f
  · subst f
    rw [T.dual]
    by_cases hu : u = v
    · subst v
      simp [T.dual]
    · simp [hu]
  · have hn : (⟨e,u,r⟩ : F.Right a b c d) ≠ ⟨f,v,s⟩ := fun h' => h (congrArg Sigma.fst h')
    rw [ite_eq_right hn,T.disjoint _ _ _ _ h,kronecker_zero,Matrix.zero_mul,Matrix.mul_zero]

theorem Rcomplete (a b c : S) :
    (∑ d, ∑ j, T.R a b c d j * T.P a b c d j) = 1 := by
  simp only [R,P,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have he (f : S) (i : Fin (F.n (b,c,f))) :
      (∑ d, ∑ j, (((1 : Matrix (V a) (V a) k) ⊗ₖ T.u b c f i) * T.u a f d j) *
        (T.p a f d j * ((1 : Matrix (V a) (V a) k) ⊗ₖ T.p b c f i))) =
          (1 : Matrix (V a) (V a) k) ⊗ₖ (T.u b c f i * T.p b c f i) := by
    simp only [Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_assoc (T.u a f _ _),← Matrix.mul_sum,
      ← Matrix.sum_mul,T.complete,Matrix.one_mul]
    rw [← mul_kronecker_mul,Matrix.one_mul]
  calc
    _ = ∑ f, ∑ i, (1 : Matrix (V a) (V a) k) ⊗ₖ (T.u b c f i * T.p b c f i) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => he f i
    _ = _ := by simp only [← kronecker_sum_right,T.complete,one_kronecker_one]

end LeanK6.Fusion.Trivalent
