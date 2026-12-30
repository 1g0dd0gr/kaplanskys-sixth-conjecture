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

public import LeanK6.TensorNorms.Filtrations.Bundle
public import LeanK6.TensorNorms.Filtrations.Costs
public import LeanK6.Divisibility.PartialTraces.PartialTrace

@[expose] public section

/-! # Cyclic operators on bundles of iterates -/
noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped TensorProduct Kronecker
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 5000
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb} (R : M.Ribbon hs)

local notation "K" => Local p

variable (X W : Tag b hb) {B : Type} [Fintype B] [DecidableEq B] (C : Action t (Local p) B)
    (L : Matrix B (X.V × B) (Local p)) (q : Matrix B W.V (Local p)) (k : Local p)

variable (i : Matrix W.V B (Local p))

include R in
theorem exists_bundle (hL : State.good (X.act.tensor (read_valid b hb) C) C L)
    (hq : State.good W.act C q) (hk : k ≠ 0) (n : ℕ) :
    Nonempty (Bundle X W C L q k M n) := by
  induction n with
  | zero => exact ⟨start X W C L q k R hq⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.next R hL hk⟩

namespace Bundle
variable {X W C L q k} {n : ℕ} (S : Bundle X W C L q k M n)
    (j : Matrix W.V B (Local p))

def wrap : Matrix S.P.V (X.V × S.P.V) K :=
  k • S.shiftM + (k^n)⁻¹ • (S.back * (j * front X W L q n) * lift X.V S.last)

theorem hit (hj : q*j = 1) : S.out * (S.back * j) = 1 := by
  exact (Matrix.mul_assoc S.out S.back j).symm.trans
    ((congrArg (fun z : Matrix B W.V K => z * j) S.section_of).trans hj)

private theorem add_wrap {F A D E T U : Type} [Field F]
    [Fintype A] [Fintype E] [Fintype T] [Fintype U] [DecidableEq T]
    (p : Matrix T A F) (u : Matrix A D F) (w : Matrix A U F)
    (j : Matrix U T F) (z : Matrix T E F) (L : Matrix E D F) (a : F)
    (hp : p * (w * j) = 1) :
    p * (u + a • (w * (j * z) * L)) = p * u + a • (z * L) := by
  rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc p,← Matrix.mul_assoc w,
    ← Matrix.mul_assoc p,hp,Matrix.one_mul]

theorem output (hj : q*j = 1) :
    S.out * S.wrap j = L * lift X.V S.out := by
  exact (add_wrap S.out (k • S.shiftM) S.back j (front X W L q n)
    (lift X.V S.last) ((k^n)⁻¹) (S.hit j hj)).trans S.residue

include R in
theorem bound (hk : k ≠ 0)
    (h : Bound M (X.prod (seq X W n)) W (j * front X W L q n) ((n+1) • ν p k)) :
    Bound M (X.prod S.P) S.P (S.wrap j) (ν p k) := by
  have e := S.shift_bound.scale k
  rw [add_zero] at e
  have f := ((S.back_bound.after h).before (S.last_bound.amplify R X)).scale ((k^n)⁻¹)
  rw [← AddValuation.map_pow,← AddValuation.map_mul,pow_succ,← mul_assoc,inv_mul_cancel₀
    (pow_ne_zero n hk),one_mul] at f
  exact e.add f
end Bundle

end LeanK6.TraceBounds.Stage
