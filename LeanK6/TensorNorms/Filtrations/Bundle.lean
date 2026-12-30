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

public import LeanK6.TensorNorms.Filtrations.Tag
public import LeanK6.TensorNorms.Filtrations.Carry

@[expose] public section

/-! # An iterated companion internal to the original word category. -/
noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped TensorProduct Kronecker
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 5000
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb} (R : M.Ribbon hs)

local notation "K" => Local p

variable (X W : Tag b hb) {B : Type} [Fintype B] [DecidableEq B] (C : Action t (Local p) B)
    (L : Matrix B (X.V × B) (Local p)) (q : Matrix B W.V (Local p)) (k : Local p)


def seq : ℕ → Tag b hb
  | 0 => W
  | n+1 => X.prod (seq n)

def step : ∀ n, Matrix B (seq X W n).V K
  | 0 => q
  | n+1 => L * lift X.V (step n)

def front (n : ℕ) : Matrix B (X.V × (seq X W n).V) K := L * lift X.V (step X W L q n)

structure Bundle (M : Forgotten b hb) (n : ℕ) where
  P : Tag b hb
  out : Matrix B P.V (Local p)
  back : Matrix P.V W.V (Local p)
  shiftM : Matrix P.V (X.V × P.V) (Local p)
  last : Matrix (seq X W n).V P.V (Local p)
  arrow : State.good P.act C out
  section_of : out * back = q
  back_bound : Bound M W P back 0
  shift_bound : Bound M (X.prod P) P shiftM 0
  last_bound : Bound M P (seq X W n) last 0
  residue : out * (k • shiftM) + (k^n)⁻¹ • (front X W L q n * lift X.V last) =
    L * lift X.V out

def start (R : M.Ribbon hs) (hq : State.good W.act C q) : Bundle X W C L q k M 0 where
  P := W
  out := q
  back := 1
  shiftM := 0
  last := (1 : Matrix W.V W.V K)
  arrow := hq
  section_of := Matrix.mul_one _
  back_bound := R.ident _
  shift_bound := Bound.zero _ _ _ _
  last_bound := R.ident _
  residue := by
    have h : q * (k • (0 : Matrix W.V (X.V × W.V) K)) +
      (k^0)⁻¹ • (L * lift X.V q * lift X.V (1 : Matrix W.V W.V K)) = L * lift X.V q := by
      have hz : q * (k • (0 : Matrix W.V (X.V × W.V) K)) = 0 :=
        (congrArg (fun z : Matrix W.V (X.V × W.V) K => q * z) (smul_zero k)).trans
          (Matrix.mul_zero q)
      rw [hz,zero_add]
      simp only [lift,pow_zero,inv_one,one_smul,Matrix.one_kronecker_one,Matrix.mul_one]
    exact h

namespace Bundle
variable {X W C L q k} {n : ℕ} (S : Bundle X W C L q k M n)

include R in
theorem next_good (hL : State.good (X.act.tensor (read_valid b hb) C) C L) :
    State.good (W.direct (X.prod S.P)).act C
      (enlarge q L S.out (W.pL (X.prod S.P)) (W.pR (X.prod S.P)) k) := by
  have hπ : Bound M (W.direct (X.prod S.P)) W (W.pL (X.prod S.P)) 0 :=
    Tag.leftOut R W (X.prod S.P)
  have hσ : Bound M (W.direct (X.prod S.P)) (X.prod S.P) (W.pR (X.prod S.P)) 0 :=
    Tag.rightOut R W (X.prod S.P)
  have hq := arrows.comp S.arrow S.back_bound.good
  rw [S.section_of] at hq
  apply (arrows _ _).add_mem (arrows.comp hq hπ.good)
  apply (arrows _ _).smul_mem
  exact arrows.comp (arrows.comp hL
    (State.tensor (read_valid b hb) X.act C S.P.act S.arrow)) hσ.good

def next (R : M.Ribbon hs) (hL : State.good (X.act.tensor (read_valid b hb) C) C L) (hk : k ≠ 0) :
    Bundle X W C L q k M (n+1) where
  P := W.direct (X.prod S.P)
  out := enlarge q L S.out (W.pL (X.prod S.P)) (W.pR (X.prod S.P)) k
  back := W.iL (X.prod S.P)
  shiftM := shift S.back S.shiftM (W.pL (X.prod S.P)) (W.pR (X.prod S.P)) (W.iR (X.prod S.P))
  last := (show Matrix (X.prod (seq X W n)).V (X.prod S.P).V K from lift X.V S.last) * W.pR (X.prod S.P)
  arrow := S.next_good R hL
  section_of := enlarge_i q L S.out (W.pL (X.prod S.P)) (W.pR (X.prod S.P)) (W.iL (X.prod S.P)) k (W.pL_iL _) (W.pR_iL _)
  back_bound := Tag.leftIn R W (X.prod S.P)
  shift_bound := by
    apply Bound.after (U:=X.prod (W.direct (X.prod S.P))) (V:=X.prod S.P)
      (show Bound M (X.prod S.P) _ _ 0 from Tag.rightIn R W (X.prod S.P))
    apply Bound.amplify R
    exact (S.back_bound.before (U:=W.direct (X.prod S.P)) (Tag.leftOut R W (X.prod S.P))).add
      (S.shift_bound.before (Tag.rightOut R W (X.prod S.P)))
  last_bound := (S.last_bound.amplify R X).before (U:=W.direct (X.prod S.P)) (Tag.rightOut R W (X.prod S.P))
  residue := advance (P:=S.P.V) (X:=X.V) (Y:=(seq X W n).V) (S:=(W.direct (X.prod S.P)).V) q L S.out S.back S.shiftM S.last (front X W L q n)
    (W.pL (X.prod S.P)) (W.pR (X.prod S.P)) (W.iR (X.prod S.P)) k n hk S.section_of (W.pL_iR _) (W.pR_iR _) S.residue

end Bundle
end LeanK6.TraceBounds.Stage
