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

public import LeanK6.InvariantTensors.TensorLattice.Words.Tests

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


namespace Blocks
variable {T} {u v w z : W S} (D : Blocks T u) (E : Blocks T v)

theorem block_comp (F : Blocks T w) (a : T.hom v w) (c : T.hom u v) (i : D.I) (l : F.I) :
    D.block F i l (compose (T.X u) (T.X v) (T.X w) a c) =
      ∑ j, compose (T.X (D.word i)) (T.X (E.word j)) (T.X (F.word l))
        (E.block F j l a) (D.block E i j c) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change F.proj l * (a.val * c.val) * D.inc i =
    ∑ j, (F.proj l * a.val * E.inc j) * (E.proj j * c.val * D.inc i)
  have e := congrArg (fun M => (F.proj l * a.val) * M * (c.val * D.inc i)) E.total
  simpa only [Matrix.mul_one,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using e.symm

theorem block_tensor (F : Blocks T w) (P : Blocks T z) (a : T.hom u v) (c : T.hom w z)
    (i : D.I) (l : F.I) (j : E.I) (r : P.I) :
    (D.tensor F).block (E.tensor P) (i,l) (j,r)
        (tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z) a c) =
      tensorMap hb (T.X (D.word i)) (T.X (E.word j)) (T.X (F.word l)) (T.X (P.word r))
        (D.block E i j a) (F.block P l r c) := by
  apply Subtype.ext
  change (E.proj j ⊗ₖ P.proj r) * (a.val ⊗ₖ c.val) * (D.inc i ⊗ₖ F.inc l) =
    (E.proj j * a.val * D.inc i) ⊗ₖ (P.proj r * c.val * F.inc l)
  rw [mul_kronecker_mul,mul_kronecker_mul]

theorem trace_insert (i : D.I) (j : E.I) (a : D.piece E i j) (c : T.hom v u) :
    trace (c.val * (D.insert E i j a).val) = trace ((E.block D j i c).val * a.val) := by
  change trace (c.val * (E.inc j * a.val * D.proj i)) =
    trace (D.proj i * c.val * E.inc j * a.val)
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem trace_blocks (a : T.hom u v) (c : T.hom v u) :
    trace (c.val * a.val) =
      ∑ i, ∑ j, trace ((E.block D j i c).val * (D.block E i j a).val) := by
  change pairing (T.X u) (T.X v) c a = _
  conv_lhs => rw [← D.assemble E a]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => D.trace_insert E i j _ c

end Blocks

end LeanK6.Divisibility.SimpleWords
