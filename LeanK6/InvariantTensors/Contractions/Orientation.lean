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

public import LeanK6.InvariantTensors.Contractions.Dual

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6800
set_option maxRecDepth 6400

namespace LeanK6.Divisibility.TensorContractions
open LeanK6.IntegralTensors LeanK6.Ribbon LeanK6.GroundField LeanK6.RegularTrace
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix LinkedPair
open scoped Kronecker TensorProduct

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {e : J ≃ₐ[K] SplitAlg K d}

local notation "S" => HopfAlgebra.antipode K (A := J)

def directed (e : J ≃ₐ[K] SplitAlg K d) (i : Fin n) :
    Bool → J →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K
  | true => component e i
  | false => Rep.dual (component e i)

def direction (turn o : Bool) := if turn then !o else o

theorem opposite_direction (turn o : Bool) : direction turn (!o) = !(direction turn o) := by
  cases turn <;> rfl

structure Strand (e : J ≃ₐ[K] SplitAlg K d) (i j : Fin n) where
  turn : Bool
  sign : K
  signed : sign = 1 ∨ sign = -1
  map : Bool → Matrix (Fin (d j)) (Fin (d i)) K
  hom : ∀ o, Rep.Hom (directed e i o) (directed e j (direction turn o)) (map o)
  cup : ∀ o, (map o ⊗ₖ map (!o)) * Rep.up K (Fin (d i)) = sign • Rep.up K (Fin (d j))
  cap : ∀ o, Rep.down K (Fin (d j)) * (map (!o) ⊗ₖ map o) = sign • Rep.down K (Fin (d i))

namespace Strand
variable {i j : Fin n}

def keep (e : J ≃ₐ[K] SplitAlg K d) (i : Fin n) : Strand e i i where
  turn := false
  sign := 1
  signed := Or.inl rfl
  map _ := 1
  hom _ := Rep.identity _
  cup _ := by rw [Matrix.one_kronecker_one, Matrix.one_mul, one_smul]
  cap _ := by rw [Matrix.one_kronecker_one, Matrix.mul_one, one_smul]

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {E F : Matrix Y X K} {s : K}

omit [Fintype Y] in
theorem cup_flip (h : (E ⊗ₖ F) * Rep.up K X = s • Rep.up K Y) :
    (F ⊗ₖ E) * Rep.up K X = s • Rep.up K Y := by
  ext ⟨a,b⟩ u
  have g := congrArg (fun M => M (b,a) u) h
  simpa [Rep.up, Rep.down, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_comm, eq_comm] using g

omit [Fintype X] in
theorem cap_flip (h : Rep.down K Y * (E ⊗ₖ F) = s • Rep.down K X) :
    Rep.down K Y * (F ⊗ₖ E) = s • Rep.down K X := by
  ext u ⟨a,b⟩
  have g := congrArg (fun M => M u (b,a)) h
  simpa [Rep.down, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_comm, eq_comm] using g

end

def reverse (w : DualWitness e i j) (B : Matrix (Fin (d j)) (Fin (d i)) K)
    (hB : Rep.Hom (component e i) (Rep.dual (component e j)) B)
    (s : K) (hs : s = 1 ∨ s = -1)
    (hu : (w.C ⊗ₖ B) * Rep.up K (Fin (d i)) = s • Rep.up K (Fin (d j)))
    (hd : Rep.down K (Fin (d j)) * (B ⊗ₖ w.C) = s • Rep.down K (Fin (d i))) :
    Strand e i j where
  turn := true
  sign := s
  signed := hs
  map o := if o then B else w.C
  hom o := by cases o; exact w.inverse_invariant; exact hB
  cup o := by cases o; exact hu; exact cup_flip hu
  cap o := by cases o; exact hd; exact cap_flip hd

def ordinary (w : DualWitness e i j) (hs : Function.Involutive S) : Strand e i j :=
  reverse w w.Bᵀ (by simpa only [Rep.double _ hs] using Rep.transpose _ _ w.invariant)
    1 (Or.inl rfl)
    (by rw [one_smul]; exact cup_natural (by rw [Matrix.transpose_transpose, w.CB]))
    (by rw [one_smul]; exact cap_natural (by rw [Matrix.transpose_transpose, w.BC]))

variable [∀ i, NeZero (d i)]

theorem self_dual (w : DualWitness e i i) (hs : Function.Involutive S) :
    ∃ a : Strand e i i, a.turn = true ∧ a.map true = w.B ∧ a.map false = w.C := by
  obtain ⟨s,h,hd,hu⟩ := w.side_exchange hs
  let I := (1 : Matrix (Fin (d i)) (Fin (d i)) K)
  have cu : (w.C ⊗ₖ w.B) * Rep.up K (Fin (d i)) = s • Rep.up K (Fin (d i)) := by
    have e₁ : w.C ⊗ₖ w.B = (I ⊗ₖ w.B) * (w.C ⊗ₖ I) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [e₁, Matrix.mul_assoc, hu, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, w.BC, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  have ca : Rep.down K (Fin (d i)) * (w.B ⊗ₖ w.C) = s • Rep.down K (Fin (d i)) := by
    have e₁ : w.B ⊗ₖ w.C = (w.B ⊗ₖ I) * (I ⊗ₖ w.C) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [e₁, ← Matrix.mul_assoc, hd, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, w.BC, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  exact ⟨reverse w w.B w.invariant s h cu ca, rfl, rfl, rfl⟩

end Strand


def IsDual (e : J ≃ₐ[K] SplitAlg K d) (i j : Fin n) : Prop :=
  component e i (S (central e j)) ≠ 0

def IsRepresentative (e : J ≃ₐ[K] SplitAlg K d) (i : Fin n) : Prop :=
  ∀ j, IsDual e i j → i ≤ j

abbrev Representatives (e : J ≃ₐ[K] SplitAlg K d) := {i // IsRepresentative e i}

theorem IsDual.symm [∀ i, NeZero (d i)] {i j : Fin n} (h : IsDual e i j)
    (hs : Function.Involutive S) : IsDual e j i := by
  intro hz
  have he := congrArg S ((central_test e j _).mpr hz)
  rw [antipode_product K, hs, map_zero] at he
  exact h ((central_test e i _).mp he)

theorem choose_strand (e : J ≃ₐ[K] SplitAlg K d) [∀ i, NeZero (d i)]
    (hs : Function.Involutive S) (i : Fin n) :
    ∃ (j : Representatives e) (w : Strand e i j.val),
      (∀ q, IsDual e i q → j.val = min i q) ∧
      (IsDual e i i → w.turn = true) ∧ (¬IsDual e i i → w.sign = 1) := by
  have hS : LinkedPair.Anti (HopfAlgebra.antipode K (A := J)) := ⟨HopfAlgebra.antipode_one, antipode_product K, hs⟩
  have unique {a b c : Fin n} (h : IsDual e a b) (h' : IsDual e a c) : b = c :=
    (dual_label e hS a).unique h h'
  obtain ⟨j,hj⟩ := (dual_label e hS i).exists
  change IsDual e i j at hj
  have label (q : Fin n) (hq : IsDual e i q) : min i j = min i q := by rw [unique hq hj]
  rcases lt_trichotomy i j with h|h|h
  · have pick : IsRepresentative e i := fun q hq => (unique hj hq) ▸ h.le
    refine ⟨⟨i,pick⟩, Strand.keep e i, ?_, fun hi => (h.ne (unique hi hj)).elim, fun _ => rfl⟩
    exact fun q hq => (min_eq_left h.le).symm.trans (label q hq)
  · subst j
    obtain ⟨b⟩ := dual_representative e hs i i hj
    obtain ⟨w,hw,_⟩ := Strand.self_dual b hs
    have pick : IsRepresentative e i := fun q hq => (unique hj hq).le
    refine ⟨⟨i,pick⟩, w, ?_, fun _ => hw, fun hn => (hn hj).elim⟩
    exact fun q hq => (min_self i).symm.trans (label q hq)
  · obtain ⟨b⟩ := dual_representative e hs i j hj
    have pick : IsRepresentative e j := fun q hq => (unique (hj.symm hs) hq) ▸ h.le
    refine ⟨⟨j,pick⟩, Strand.ordinary b hs, ?_, fun _ => rfl, fun _ => rfl⟩
    exact fun q hq => (min_eq_right h.le).symm.trans (label q hq)

end LeanK6.Divisibility.TensorContractions
end
