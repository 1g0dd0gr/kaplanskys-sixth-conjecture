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

public import LeanK6.TensorNorms.SimpleObjects.Units

/-! # Coordinates of maps with one simple endpoint -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Decomp
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x}
    {X : Letter.{0} t x} (P : Decomp L X) (H : Family L) (a : S)

def incl (i : Fin (P.n a)) : Maps (L a) X := ⟨P.u a i,P.hu _ _⟩
def proj (i : Fin (P.n a)) : Maps X (L a) := ⟨P.p a i,P.hp _ _⟩

def colCoord : Maps (L a) X →ₗ[K] (Fin (P.n a) → K) where
  toFun f i := (P.p a i * f.val) (point H a) (point H a)
  map_add' f g := by ext; simp [Matrix.mul_add]
  map_smul' r f := by ext; simp [Matrix.mul_smul]

def rowCoord : Maps X (L a) →ₗ[K] (Fin (P.n a) → K) where
  toFun f i := (f.val * P.u a i) (point H a) (point H a)
  map_add' f g := by ext; simp [Matrix.add_mul]
  map_smul' r f := by ext; simp [Matrix.smul_mul]

theorem col_scalar (f : Maps (L a) X) (i : Fin (P.n a)) :
    P.p a i * f.val = P.colCoord H a f i • 1 := by
  obtain ⟨z,hz⟩ := H.schur a _ (Maps.comp (P.hp a i) f.property)
  change _ = (P.p a i * f.val) (point H a) (point H a) • 1
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem row_scalar (f : Maps X (L a)) (i : Fin (P.n a)) :
    f.val * P.u a i = P.rowCoord H a f i • 1 := by
  obtain ⟨z,hz⟩ := H.schur a _ (Maps.comp f.property (P.hu a i))
  change _ = (f.val * P.u a i) (point H a) (point H a) • 1
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem col_self (i j : Fin (P.n a)) :
    P.colCoord H a (P.incl a i) j = if j = i then 1 else 0 := by
  change (P.p a j * P.u a i) (point H a) (point H a) = _
  rw [P.dual]
  split <;> simp

theorem row_self (i j : Fin (P.n a)) :
    P.rowCoord H a (P.proj a i) j = if i = j then 1 else 0 := by
  change (P.p a i * P.u a j) (point H a) (point H a) = _
  rw [P.dual]
  split <;> simp

theorem col_expand (f : Maps (L a) X) :
    (∑ i, P.colCoord H a f i • P.incl a i) = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change ∑ i, P.colCoord H a f i • P.u a i = f.val
  conv_rhs => rw [← Matrix.one_mul f.val,← P.complete,Matrix.sum_mul]
  rw [Fintype.sum_eq_single a]
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,P.col_scalar H,Matrix.mul_smul,Matrix.mul_one]
  · intro b hb
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_assoc,H.off a b (Ne.symm hb) _ (Maps.comp (P.hp b i) f.property),
      Matrix.mul_zero]

theorem row_expand_simple (f : Maps X (L a)) :
    (∑ i, P.rowCoord H a f i • P.proj a i) = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change ∑ i, P.rowCoord H a f i • P.p a i = f.val
  conv_rhs => rw [← Matrix.mul_one f.val,← P.complete,Matrix.mul_sum]
  rw [Fintype.sum_eq_single a]
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc,P.row_scalar H,Matrix.smul_mul,Matrix.one_mul]
  · intro b hb
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Matrix.mul_assoc,H.off b a hb _ (Maps.comp f.property (P.hu b i)),Matrix.zero_mul]

def colEquiv : Maps (L a) X ≃ₗ[K] (Fin (P.n a) → K) where
  toLinearMap := P.colCoord H a
  invFun c := ∑ i, c i • P.incl a i
  left_inv := P.col_expand H a
  right_inv := by intro c; ext; simp [map_sum,P.col_self]

def rowEquiv : Maps X (L a) ≃ₗ[K] (Fin (P.n a) → K) where
  toLinearMap := P.rowCoord H a
  invFun c := ∑ i, c i • P.proj a i
  left_inv := P.row_expand_simple H a
  right_inv := by intro c; ext; simp [map_sum,P.row_self]

include H in
theorem mult_col : P.n a = finrank K (Maps (L a) X) := by
  rw [(P.colEquiv H a).finrank_eq,finrank_pi,Fintype.card_fin]

include H in
theorem mult_row : P.n a = finrank K (Maps X (L a)) := by
  rw [(P.rowEquiv H a).finrank_eq,finrank_pi,Fintype.card_fin]

theorem dimension [CharZero K] :
    ∑ a, P.n a * Fintype.card (L a).V = Fintype.card X.V := by
  have h := congrArg Matrix.trace P.complete
  simp only [trace_sum,trace_mul_comm (P.u _ _),P.dual,ite_true,trace_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply (Nat.cast_injective (R := K))
  simpa only [Nat.cast_sum,Nat.cast_mul] using h

end LeanK6.Simple.Decomp
