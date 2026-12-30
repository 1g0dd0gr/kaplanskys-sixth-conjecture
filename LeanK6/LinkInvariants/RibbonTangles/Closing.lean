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

public import LeanK6.LinkInvariants.RibbonTangles.Join
public import LeanK6.LinkInvariants.RibbonTangles.Meridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Closing a component by the meridians of its residual cables (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Pack

variable {I : Type*} {m : I → ℕ} {L : Integral K J}
    (A : ∀ i, Cable ρ T hs L (m i)) {s t : List I}
    {E : Type} {c : E → I} {u v w z : List E}


attribute [local implicit_reducible] bundle

theorem sum_box {X Y U V : Type} [Fintype U] [Fintype V]
    (P : U → Matrix X X K) (Q : V → Matrix Y Y K) :
    (∑ a, P a) ⊗ₖ (∑ b, Q b) = ∑ a, ∑ b, P a ⊗ₖ Q b := by
  ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

def projector (s : List I) : Matrix (bundle A s).V (bundle A s).V K :=
  ∑ i, col A s i * row A s i

theorem projector_empty : projector A [] = 1 := by
  let _ : Unique (WordIndex m []) :=
    ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
  rw [projector,Fintype.sum_unique,col,row,Matrix.one_mul]

theorem projector_cons (i : I) :
    projector A (i :: s) = (A i).X.P L.e ⊗ₖ projector A s := by
  rw [projector,← (splitHead m i s).sum_comp,Fintype.sum_prod_type]
  simp only [col_head,row_head]
  rw [← (A i).project,projector,sum_box]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact outer_pair ((A i).col x) (col A s y) ((A i).row x) (row A s y)

theorem trace_read (s : List I) (f : Matrix (bundle A s).V (bundle A s).V K) :
    ∑ x : WordIndex m s, values A (s := s) (t := s) f x x = Matrix.trace (f * projector A s) := by
  rw [projector,Matrix.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_assoc f,Matrix.trace_mul_comm,Matrix.trace,Fintype.sum_unique,
    Matrix.diag_apply,← Matrix.mul_assoc]
  rfl

abbrev Labels (n : ℕ) (s : List I) := WordIndex (fun _ : I => n) s

def weight (d : Fin n → ℕ) : (s : List I) → Labels n s → ℤ
  | [], _ => 1
  | i :: s, x =>
      let a := (splitHead (fun _ : I => n) i s).symm x
      (d a.1 : ℤ) * weight d s a.2

omit [∀ i, NeZero (d i)] in
theorem weight_head (i : I) (x : Fin n × Labels n s) :
    weight d (i :: s) (splitHead (fun _ : I => n) i s x) =
      (d x.1 : ℤ) * weight d s x.2 := by
  rw [weight,Equiv.symm_apply_apply]

/-- One oriented meridian for each residual cable. -/
def rings : (s : List I) → Labels n s → Matrix (bundle A s).V (bundle A s).V K
  | [], _ => 1
  | i :: s, x =>
      let a := (splitHead (fun _ : I => n) i s).symm x
      (A i).X.P (T.drinfeld (character ρ a.1)) ⊗ₖ rings s a.2

theorem rings_head (i : I) (x : Fin n × Labels n s) :
    rings A (i :: s) (splitHead (fun _ : I => n) i s x) =
      (A i).X.P (T.drinfeld (character ρ x.1)) ⊗ₖ rings A s x.2 := by
  rw [rings,Equiv.symm_apply_apply]

theorem meridians (s : List I) (x : Labels n s) :
    (bundle A s).chart.front.Map (bundle A s).chart.front (rings A s x) := by
  induction s with
  | nil => exact Grid.Map.id _
  | cons i s ih =>
      obtain ⟨a,rfl⟩ := (splitHead (fun _ : I => n) i s).surjective x
      rw [rings_head]
      exact ((A i).X.meridian a.1).prod (ih a.2)

variable {N : ℕ} (R : LinkedPair.Row ρ T L N)

include R in
theorem expand (s : List I) :
    (N : K)^(2 * s.length) • projector A s =
      ∑ x : Labels n s, (weight d s x : K) • rings A s x := by
  induction s with
  | nil =>
      let _ : Unique (Labels n ([] : List I)) :=
        ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
      rw [Fintype.sum_unique,projector_empty,weight,rings]
      simp
  | cons i s ih =>
      have h := congrArg (A i).X.P (LinkedPair.Row.expansion ρ T L R)
      simp only [map_smul,map_sum] at h
      have hstep : (N : K)^(2 * (i :: s).length) • projector A (i :: s) =
          ((N : K)^2 • (A i).X.P L.e) ⊗ₖ ((N : K)^(2*s.length) • projector A s) := by
        rw [List.length_cons,Nat.mul_succ,pow_add,projector_cons,
          Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,mul_comm ((N : K)^2)]
      rw [hstep,h,ih,sum_box,← (splitHead (fun _ : I => n) i s).sum_comp,Fintype.sum_prod_type]
      simp only [weight_head,rings_head,Matrix.smul_kronecker,Matrix.kronecker_smul,
        smul_smul,Int.cast_mul,Int.cast_natCast,mul_comm]

variable {Allowed : K → Prop} (B : Closures ρ T Allowed)

include R B in
theorem close {F : Array K m s s} (hF : drawn A s s F) :
    ∃ (q : ℕ) (z : Fin q → ℤ) (D : Fin q → K), (∀ i, Allowed (D i)) ∧
      (N : K)^(2 * s.length) * ∑ j, F j j = ∑ i, (z i : K) * D i := by
  obtain ⟨f,hf,rfl⟩ := hF
  let e := (Fintype.equivFin (Labels n s)).symm
  refine ⟨_,weight d s ∘ e,fun i => Matrix.trace (f * rings A s (e i)),?_,?_⟩
  · exact fun i => ((meridians A s (e i)).trans hf.diagram).trace B
  · rw [trace_read,← smul_eq_mul,← Matrix.trace_smul,← Matrix.mul_smul,expand A R,
      Matrix.mul_sum,Matrix.trace_sum]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul])
      (e.sum_comp (fun i => (weight d s i : K) * Matrix.trace (f * rings A s i))).symm

include R B in
theorem calculus : Calculus (drawn A) N Allowed where
  reorder h p q := reorder A h p q
  join h k p q := join A h k p q
  close h := close A R B h

end Pack
end LeanK6.Ribbon
