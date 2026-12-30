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

public import LeanK6.TensorNorms.CompatibleBases.Arrow

/-! # Scalar normalization of an isomorphism of simple objects -/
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
set_option maxHeartbeats 130000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable {T G} {u v : W S} (D : T.Good N G)

variable (T G)

/-- The chosen isomorphism is allowed to change by a scalar from stage to
stage. Neither direction has been put among the structural constants. -/
structure Scaled (u v : W S) (q : Iso (T.X u) (T.X v)) (s : ℕ → kˣ) : Prop where
  forward : T.Bound G u v (fun n => (s n : k) • q.f)
  backward : T.Bound G v u (fun n => (↑((s n)⁻¹) : k) • q.g)

namespace Scaled
variable {T G} {q : Iso (T.X u) (T.X v)} {s : ℕ → (PadicAlgCl p)ˣ}

theorem fixed (q' : Iso (T.X u) (T.X v))
    (h : T.Scaled G u v q s) (z : kˣ)
    (hf : q'.f = (z : k) • q.f) (hg : q'.g = (↑(z⁻¹) : k) • q.g) :
    T.Scaled G u v q' s := by
  constructor
  · apply (h.forward.fixed (z : k)).congr
    intro n
    rw [hf,smul_smul,smul_smul,mul_comm]
  · apply (h.backward.fixed (↑(z⁻¹) : k)).congr
    intro n
    rw [hg,smul_smul,smul_smul,mul_comm]

theorem unique_label {a : S} {q : Iso (T.X (.atom a)) (T.X v)}
    (h : T.Scaled G (.atom a) v q s) (q' : Iso (T.L a) (T.X v)) :
    T.Scaled G (.atom a) v q' s := by
  obtain ⟨z,hf,hg⟩ := T.family.iso_units a q q'
  exact fixed (T := T) (u := .atom a) (v := v) q' h z hf hg

end Scaled
end LeanK6.Simple.Data
