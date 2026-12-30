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

public import LeanK6.TensorNorms.CompatibleBases.Bend

/-! # Transposition and the opposite dual identification -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
set_option Elab.async false
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable {T G} {u v : W S} (D : T.Good N G)

namespace Bound
include D

theorem transpose_pair {f : ℕ → T.Mat u v} (hf : T.Bound G u v.dual f) :
    T.Bound G v u.dual (fun n => (f n)ᵀ) := by
  have h := comp D (Bound.transpose (u := u) (v := v.dual) D hf) (D.pivot v).bound
  change T.Bound G v u.dual (fun n => (f n)ᵀ * (1 : Matrix (T.X v).V (T.X v).V k)) at h
  simpa only [Matrix.mul_one] using h

theorem transpose_inverse {f : ℕ → T.Mat u v} (hf : T.Bound G u.dual v f) :
    T.Bound G v.dual u (fun n => (f n)ᵀ) := by
  have h := comp D (D.pivotInv u).bound (Bound.transpose (u := u.dual) (v := v) D hf)
  change T.Bound G v.dual u (fun n => (1 : Matrix (T.X u).V (T.X u).V k) * (f n)ᵀ) at h
  simpa only [Matrix.one_mul] using h

end Bound

namespace Scaled
variable {s : ℕ → (PadicAlgCl p)ˣ}

include D in
theorem opposite {q : Iso (T.X u) (T.X v.dual)} (h : T.Scaled G u v.dual q s) :
    T.Scaled G v u.dual (Legal.transpose_iso (U := T.X u) (V := T.X v) T.legal q) s := by
  constructor
  · apply (Bound.transpose_pair (u := u) (v := v) D h.forward).congr
    intro n
    exact Matrix.transpose_smul _ _
  · apply (Bound.transpose_inverse (u := v) (v := u) D h.backward).congr
    intro n
    exact Matrix.transpose_smul _ _

end Scaled
end LeanK6.Simple.Data
