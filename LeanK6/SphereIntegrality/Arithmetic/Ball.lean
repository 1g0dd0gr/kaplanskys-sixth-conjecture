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

public import LeanK6.SphereIntegrality.Arithmetic.DescentFamily
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Prime-to-residue descent.  The r-th power map cannot move an
element of a small ℓ-adic congruence subgroup into any strictly deeper
ball if r is prime to ℓ. No local compactness of the algebraic closure
is used. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Congruence
open IsUltrametricDist
variable {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ} [Fact l.Prime]
  {A B : Matrix I I (PadicAlgCl l)} {d : ℝ}

def Tiny (d : ℝ) (A : Matrix I I (PadicAlgCl l)) : Prop := ∀ i j, ‖A i j‖ < d

theorem Tiny.add (a : Tiny d A) (b : Tiny d B) : Tiny d (A+B) :=
  fun i j => (norm_add_le_max _ _).trans_lt (max_lt (a i j) (b i j))

theorem Tiny.sub (a : Tiny d A) (b : Tiny d B) : Tiny d (A-B) := by
  rw [sub_eq_add_neg]
  exact a.add (show Tiny d (-B) from fun i j => by rw [Matrix.neg_apply,norm_neg]; exact b i j)

theorem Tiny.mul (hd : 0 < d) (a : Tiny 1 A) (b : ∀ i j, ‖B i j‖ ≤ d) :
    Tiny d (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty,norm_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (b k j) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hd (a i k))

def Near (d : ℝ) (A : Matrix I I (PadicAlgCl l)) : Prop := Tiny d (A-1)

theorem Near.one (hd : 0 < d) : Near d (1 : Matrix I I (PadicAlgCl l)) := by
  intro i j
  simpa only [sub_self,Matrix.zero_apply,norm_zero] using hd

theorem product_delta (A B : Matrix I I (PadicAlgCl l)) :
    A*B-1 = (A-1)*(B-1) + (A-1) + (B-1) := by
  rw [mul_sub,sub_mul,one_mul,mul_one]
  abel

theorem Near.mul (hd : 0 < d) (le : d ≤ 1) (a : Near d A) (b : Near d B) :
    Near d (A*B) := by
  unfold Near at *
  rw [product_delta]
  have a' : Tiny 1 (A-1) := fun i j => (a i j).trans_le le
  exact ((Tiny.mul hd a' (fun i j => (b i j).le)).add a).add b

theorem Near.pow (a : Near 1 A) (n : ℕ) : Near 1 (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Near.one zero_lt_one
  | succ n ih => rw [pow_succ]; exact Near.mul zero_lt_one le_rfl ih a

theorem linear_term (a : Near 1 A) (hd : 0 < d) (b : ∀ i j, ‖(A-1) i j‖ ≤ d)
    (n : ℕ) : Tiny d ((A^n-1) - n • (A-1)) := by
  induction n with
  | zero =>
    intro i j
    simpa only [pow_zero,sub_self,zero_smul,Matrix.zero_apply,norm_zero] using hd
  | succ n ih =>
    have e : (A^(n+1)-1) - (n+1) • (A-1) =
        ((A^n-1)-n • (A-1)) + (A^n-1)*(A-1) := by
      rw [pow_succ,product_delta,add_nsmul,one_nsmul]
      abel
    rw [e]
    exact ih.add (Tiny.mul hd (a.pow n) b)

theorem recover (a : Near 1 A) {r : ℕ} (hr : l.Coprime r)
    (hd : 0 < d) (b : Near d (A^r)) : Near d A := by
  have hu : ‖(r : PadicAlgCl l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)),PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr hr
  intro i j
  by_contra! h
  letI : Nonempty I := ⟨i⟩
  obtain ⟨⟨u,v⟩,hm⟩ := Finite.exists_max (fun z : I × I => ‖(A-1) z.1 z.2‖)
  let M := ‖(A-1) u v‖
  have bound : d ≤ M := h.trans (hm (i,j))
  have t : Tiny M (A^r-1) := fun x y => (b x y).trans_le bound
  have q := t.sub (linear_term a (hd.trans_le bound) (fun x y => hm (x,y)) r)
  rw [sub_sub_cancel] at q
  have bad := q u v
  rw [Matrix.smul_apply,nsmul_eq_mul,norm_mul,hu,one_mul] at bad
  exact lt_irrefl M bad

end Congruence
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
