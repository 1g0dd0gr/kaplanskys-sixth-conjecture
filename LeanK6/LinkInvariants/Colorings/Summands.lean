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

public import LeanK6.LinkInvariants.FramedLinks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400

namespace LeanK6.Divisibility.Colors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open Matrix
open scoped Kronecker

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {C : Type} {N : C → ℕ}

structure Summands (ρ : J ≃ₐ[K] SplitAlg K d) {m : ℕ}
    (P : J →ₐ[K] Matrix (Fin m) (Fin m) K) where
  copies : Code.Carrier
  color : copies.base → Fin n
  inc : ∀ i, Matrix (Fin m) (Fin (d (color i))) K
  proj : ∀ i, Matrix (Fin (d (color i))) (Fin m) K
  hom : ∀ i, Rep.Hom (Code.simple ρ (color i)) P (inc i)
  back : ∀ i, Rep.Hom P (Code.simple ρ (color i)) (proj i)
  diag : ∀ i, proj i * inc i = 1
  off : ∀ i j, i ≠ j → proj i * inc j = 0
  total : ∑ i, inc i * proj i = 1

theorem summands [∀ i, NeZero (d i)] (ρ : J ≃ₐ[K] SplitAlg K d) {m : ℕ}
    (P : J →ₐ[K] Matrix (Fin m) (Fin m) K) : Nonempty (Summands ρ P) := by
  obtain ⟨I,hI,hI',f,E,F,h,h',hE⟩ := Atomic.factor ρ P
  let D := fun i => Fin (d (f i))
  let A := fun i => Code.simple ρ (f i)
  have hF : Rep.Hom P (Rep.direct A) F := by
    intro g
    conv_lhs => lhs; rw [← Matrix.one_mul (Rep.direct A g), ← h', Matrix.mul_assoc, ← hE g]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,h,Matrix.mul_one]
  refine ⟨⟨{base := I}, f, (fun i => E * Rep.inj K D i), (fun i => (Rep.inj K D i)ᵀ * F),
    (fun i => Rep.comp _ _ _ (Rep.inc A i) hE),
    (fun i => Rep.comp _ _ _ hF (Rep.proj A i)), ?_, ?_, ?_⟩⟩
  · intro i
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F,h',Matrix.one_mul,Rep.proj_inj]
  · intro i j hij
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F,h',Matrix.one_mul,Rep.proj_inj_ne hij]
  · change ∑ i : I, E * Rep.inj K D i * ((Rep.inj K D i)ᵀ * F) = 1
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_sum, Rep.inj_total, Matrix.one_mul, h]

theorem sum_tensor {I L X Y Z W : Type} [Fintype I] [Fintype L]
    (f : I → Matrix X Y K) (g : L → Matrix Z W K) :
    ∑ i : I × L, f i.1 ⊗ₖ g i.2 = (∑ i, f i) ⊗ₖ (∑ j, g j) := by
  ext ⟨x,z⟩ ⟨y,w⟩
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

variable {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K}
    (S : ∀ c, Summands ρ (P c))

def choices : Ends C → Code.Carrier
  | .empty => { base := Unit }
  | .strand c _ => (S c).copies
  | .beside a b => { base := (choices a).base × (choices b).base }

abbrev Index (a : Ends C) := (choices S a).base

def simple : ∀ a : Ends C, Index S a → Ends (Fin n)
  | .empty, _ => .empty
  | .strand c o, i => .strand ((S c).color i) o
  | .beside a b, i => .beside (simple a i.1) (simple b i.2)

def inc : ∀ (a : Ends C) (i : Index S a), Matrix (V N a) (V d (simple S a i)) K
  | .empty, _ => (1 : Matrix Unit Unit K)
  | .strand c true, i => (S c).inc i
  | .strand c false, i => (S c).proj i |>.transpose
  | .beside a b, i => inc a i.1 ⊗ₖ inc b i.2

def proj : ∀ (a : Ends C) (i : Index S a), Matrix (V d (simple S a i)) (V N a) K
  | .empty, _ => (1 : Matrix Unit Unit K)
  | .strand c true, i => (S c).proj i
  | .strand c false, i => (S c).inc i |>.transpose
  | .beside a b, i => proj a i.1 ⊗ₖ proj b i.2

theorem intertwines (a : Ends C) (i : Index S a) :
    Rep.Hom (Links.act (Code.simple ρ) (simple S a i)) (Links.act P a) (inc S a i) := by
  induction a with
  | empty => exact Rep.identity (Rep.unit K J)
  | strand c o =>
    cases o
    · exact Rep.transpose _ _ ((S c).back i)
    · exact (S c).hom i
  | beside a b ha hb => exact Rep.tensor_map _ _ _ _ (ha i.1) (hb i.2)

theorem diagonal (a : Ends C) (i : Index S a) : proj S a i * inc S a i = 1 := by
  induction a with
  | empty => exact Matrix.one_mul (1 : Matrix Unit Unit K)
  | strand c o =>
    cases o
    · simp only [proj,inc,← Matrix.transpose_mul,(S c).diag,Matrix.transpose_one]
    · exact (S c).diag i
  | beside a b ha hb =>
    rw [proj,inc,← Matrix.mul_kronecker_mul,ha, hb,Matrix.one_kronecker_one]

theorem off_diagonal (a : Ends C) (i j : Index S a) (h : i ≠ j) :
    proj S a i * inc S a j = 0 := by
  induction a with
  | empty => exact False.elim (h (Subsingleton.elim (α := Unit) i j))
  | strand c o =>
    cases o
    · rw [proj,inc,← Matrix.transpose_mul,(S c).off _ _ h.symm,Matrix.transpose_zero]
    · exact (S c).off i j h
  | beside a b ha hb =>
    rw [proj,inc,← Matrix.mul_kronecker_mul]
    by_cases h₁ : i.1 = j.1
    · rw [hb _ _ (fun h₂ => h (Prod.ext h₁ h₂)),Matrix.kronecker_zero]
    · rw [ha _ _ h₁, Matrix.zero_kronecker]

theorem total (a : Ends C) : ∑ i, inc S a i * proj S a i = 1 := by
  induction a with
  | empty =>
    change ∑ _ : Unit, (1 : Matrix Unit Unit K) * 1 = 1
    simp
  | strand c o =>
    cases o
    · simp only [inc,proj,← Matrix.transpose_mul,← Matrix.transpose_sum]
      exact (congrArg Matrix.transpose (S c).total).trans Matrix.transpose_one
    · exact (S c).total
  | beside a b ha hb =>
    refine Eq.trans ?_ ((sum_tensor (fun i => inc S a i * proj S a i)
      (fun j => inc S b j * proj S b j)).trans (by rw [ha,hb,Matrix.one_kronecker_one]))
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inc,proj,← Matrix.mul_kronecker_mul]

end LeanK6.Divisibility.Colors
end
