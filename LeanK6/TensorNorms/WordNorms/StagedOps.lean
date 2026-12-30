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

public import LeanK6.TensorNorms.WordNorms.Staged

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Stability under all marked operations -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker


namespace Loom
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}

variable (L : Loom hb N hs)
  {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}

theorem mark {f : Matrix V.V U.V (Local p)} (e : Sign hb hs u v f) :
    (L.lane u v).Staged (fun _ => f) :=
  Prism.Staged.of_coeff (fun _ => ⟨_,L.listed e.mark⟩) fun i => (L.point e.mark i).shield

theorem after {g : ℕ → Matrix W.V V.V (Local p)} {f : ℕ → Matrix V.V U.V (Local p)}
    (hg : (L.lane v w).Staged g) (hf : (L.lane u v).Staged f) :
    (L.lane u w).Staged (fun k => g k * f k) := by
  induction hg with
  | lane i =>
    induction hf with
    | lane j =>
      exact Prism.Staged.of_coeff (fun k => ⟨_, Maps.comp
        ((L.lane v w).basis k i).property ((L.lane u v).basis k j).property⟩)
          fun a => (L.comp u v w i j a).shield
    | zero => simp only [Matrix.mul_zero]; exact .zero
    | plus _ _ ih jh => simp only [Matrix.mul_add]; exact ih.plus jh
    | scale hc _ ih => simp only [Matrix.mul_smul]; exact .scale hc ih
  | zero => simp only [Matrix.zero_mul]; exact .zero
  | plus _ _ ih jh => simp only [Matrix.add_mul]; exact ih.plus jh
  | scale hc _ ih => simp only [Matrix.smul_mul]; exact .scale hc ih

theorem beside {f : ℕ → Matrix V.V U.V (Local p)} {g : ℕ → Matrix Z.V W.V (Local p)}
    (hf : (L.lane u v).Staged f) (hg : (L.lane w z).Staged g) :
    (L.lane (u.tensor w) (v.tensor z)).Staged (fun k => f k ⊗ₖ g k) := by
  induction hf with
  | lane i =>
    induction hg with
    | lane j =>
      exact Prism.Staged.of_coeff (fun k => ⟨_, Maps.tensor b hb
        ((L.lane u v).basis k i).property ((L.lane w z).basis k j).property⟩)
          fun a => (L.tensor u v w z i j a).shield
    | zero => simp only [Matrix.kronecker_zero]; exact .zero
    | plus _ _ ih jh => simp only [Matrix.kronecker_add]; exact ih.plus jh
    | scale hc _ ih => simp only [Matrix.kronecker_smul]; exact .scale hc ih
  | zero => simp only [Matrix.zero_kronecker]; exact .zero
  | plus _ _ ih jh => simp only [Matrix.add_kronecker]; exact ih.plus jh
  | scale hc _ ih => simp only [Matrix.smul_kronecker]; exact .scale hc ih

theorem close {f : ℕ → Matrix V.V U.V (Local p)} {g : ℕ → Matrix U.V V.V (Local p)}
    (hf : (L.lane u v).Staged f) (hg : (L.lane v u).Staged g) :
    Shield (fun k => Matrix.trace (f k * g k)) := by
  induction hf with
  | lane i =>
    induction hg with
    | lane j => exact (L.trace u v i j).shield
    | zero => simp only [Matrix.mul_zero]; exact Shield.const _
    | plus _ _ ih jh => simp only [Matrix.mul_add,Matrix.trace_add]; exact ih.add jh
    | scale hc _ ih => simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]; exact hc.mul ih
  | zero => simp only [Matrix.zero_mul]; exact Shield.const _
  | plus _ _ ih jh => simp only [Matrix.add_mul,Matrix.trace_add]; exact ih.add jh
  | scale hc _ ih => simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]; exact hc.mul ih

end Loom
end LeanK6.Power.Half.Double
