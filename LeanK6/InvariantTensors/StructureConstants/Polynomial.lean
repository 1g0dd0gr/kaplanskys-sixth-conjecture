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

public import LeanK6.InvariantTensors.OrbitClosure.Equations
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Average

/-! # Polynomial identities of the associator hold on the orbit closure -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit LeanK6.Rigidity MvPolynomial Matrix

variable {I J k A B D : Type} [Field k]

/-- A scalar function of the entries, represented by one fixed polynomial. -/
def Regular (f : (I → k) → k) : Prop :=
  ∃ P : MvPolynomial I k, ∀ x, eval x P = f x

theorem reg_entry (i : I) : Regular (k := k) (fun x => x i) :=
  ⟨X i,fun _ => eval_X _⟩

theorem reg_const (c : k) : Regular (I := I) (fun _ => c) :=
  ⟨C c,fun _ => eval_C _⟩

variable {f g : (I → k) → k}

theorem Regular.mul (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x * g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun x => by rw [map_mul,hP,hQ]⟩

theorem reg_sum [Fintype A] {u : (I → k) → A → k}
    (hu : ∀ i, Regular fun x => u x i) : Regular fun x => ∑ i, u x i := by
  unfold Regular at hu
  choose P hP using hu
  exact ⟨∑ i, P i,fun x => by simp only [map_sum,hP]⟩

def RegularMat (M : (I → k) → Matrix A B k) : Prop :=
  ∀ i j, Regular fun x => M x i j

theorem reg_matrix (M : Matrix A B k) : RegularMat (I := I) (fun _ => M) :=
  fun i j => reg_const (M i j)

theorem RegularMat.mul [Fintype B] {M : (I → k) → Matrix A B k}
    {N : (I → k) → Matrix B D k} (hm : RegularMat M) (hn : RegularMat N) :
    RegularMat fun x => M x * N x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact reg_sum fun l => (hm i l).mul (hn l j)

variable {d : I → ℕ} {s t : J → List I} {x y : Coefficient d s t → k}

theorem OnClosure.identity (hy : OnClosure d s t x y)
    {u : (Coefficient d s t → k) → k} (hu : Regular u) {z : k}
    (h : ∀ g, IsGauge d g → u (transformed d s t x g) = z) : u y = z := by
  obtain ⟨P,hP⟩ := hu
  have he := hy (P - C z) (fun g hg => by rw [map_sub,hP,h g hg,eval_C,sub_self])
  rwa [map_sub,hP,eval_C,sub_eq_zero] at he

variable {S : Type} [Fintype S] [DecidableEq S] {F : Rules S}
    {M : (Coefficient d s t → k) → F.Associator k}

/-- No restriction on the sizes of the individual trivalent gauges is used.
Only the associator and inverse coordinates appear in these equations. -/
structure RegularAssoc (M : (Coefficient d s t → k) → F.Associator k) : Prop where
  forward : ∀ a b c e, RegularMat fun x => (M x).m a b c e
  backward : ∀ a b c e, RegularMat fun x => (M x).inv a b c e

theorem OnClosure.leftInverse (hy : OnClosure d s t x y) (hr : RegularAssoc M)
    (h : ∀ g, IsGauge d g → F.LeftInverse (M (transformed d s t x g))) :
    F.LeftInverse (M y) := by
  intro a b c e
  ext i j
  apply hy.identity (((hr.backward a b c e).mul (hr.forward a b c e)) i j)
  intro g hg
  exact congrArg (fun Q => Q i j) (h g hg a b c e)

theorem OnClosure.averaging (hy : OnClosure d s t x y) (hr : RegularAssoc M)
    (h : ∀ g, IsGauge d g → F.Averaging (M (transformed d s t x g))) :
    F.Averaging (M y) := by
  intro Z a b e i j
  have hr' : Regular fun y => F.averageTrace a b e i j
      (fun c d => (M y).inv a b c d * F.rightDiff Z a b c d * (M y).m a b c d) := by
    unfold Rules.averageTrace
    refine reg_sum fun c => reg_sum fun d => (reg_const _).mul (reg_sum fun r => ?_)
    exact (((hr.backward a b c d).mul (reg_matrix (F.rightDiff Z a b c d))).mul
       (hr.forward a b c d)) ⟨e,i,r⟩ ⟨e,j,r⟩
  exact hy.identity hr' fun g hg => h g hg Z a b e i j

end LeanK6.Closure
