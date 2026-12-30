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

public import LeanK6.InvariantTensors.FusionRules.Trace
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Average

/-! # A complete family of trivalent inclusions and projections -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open LeanK6.Rigidity Matrix

variable {S : Type} [Fintype S] (F : Rules S) (V : S → Type)
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] (k : Type) [Field k]

/-- Schur's lemma applied to the ordinary partial traces is encoded in
the final three fields. Their scalar values are computed below. -/
structure Trivalent where
  card : ∀ a, Fintype.card (V a) = F.d a
  u : ∀ a b c, Fin (F.n (a,b,c)) → Matrix (V a × V b) (V c) k
  p : ∀ a b c, Fin (F.n (a,b,c)) → Matrix (V c) (V a × V b) k
  dual : ∀ a b c i j, p a b c i * u a b c j = if i = j then 1 else 0
  disjoint : ∀ a b c d, c ≠ d → ∀ i j, p a b c i * u a b d j = 0
  complete : ∀ a b, ∑ c, ∑ i, u a b c i * p a b c i = 1
  rscalar : ∀ a b c i j, ∃ z : k, second (u a b c i * p a b c j) = z • 1
  lscalar : ∀ a b c i j, ∃ z : k, first (u a b c i * p a b c j) = z • 1
  lzero : ∀ a b b' c, b ≠ b' → ∀ i j, first (u a b c i * p a b' c j) = 0

namespace Trivalent
variable {F V k} (T : Trivalent F V k)

theorem scalar_trace (a b c : S) (i j : Fin (F.n (a,b,c))) :
    trace (T.u a b c i * T.p a b c j) = if i = j then (F.d c : k) else 0 := by
  rw [trace_mul_comm,T.dual]
  simp only [eq_comm (a := j) (b := i)]
  split
  · rw [trace_one,T.card]
  · exact trace_zero _ _

variable [CharZero k]

theorem right_trace (a b c : S) (i j : Fin (F.n (a,b,c))) :
    second (T.u a b c i * T.p a b c j) =
      (if i = j then (F.d c : k) / F.d a else 0) • 1 := by
  have hn : (Fintype.card (V a) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((T.card a).symm ▸ (F.pos a).ne')
  rw [scalar_of_trace _ (T.rscalar a b c i j) hn,trace_second,T.scalar_trace,T.card]
  split <;> simp

theorem left_trace (a b c : S) (i j : Fin (F.n (a,b,c))) :
    first (T.u a b c i * T.p a b c j) =
      (if i = j then (F.d c : k) / F.d b else 0) • 1 := by
  have hn : (Fintype.card (V b) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((T.card b).symm ▸ (F.pos b).ne')
  rw [scalar_of_trace _ (T.lscalar a b c i j) hn,trace_first,T.scalar_trace,T.card]
  split <;> simp

end Trivalent
end LeanK6.Fusion
