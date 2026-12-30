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

public import LeanK6.TensorNorms.CompatibleBases.UnitBound
public import LeanK6.TensorNorms.CompatibleBases.Fitted

/-! # All changes of basis use the same limiting structural constants -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Tree LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open LeanK6.Orthogonal LeanK6.IntegralTensors LeanK6.AllWords Filter
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 225000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J))}
    {L' : S → Letter.{0} t (read c)} {D : Shape S} {F : Rules S}
    {N : ℕ} (T : Data b hb hs S) (R : Bridge hb hc hs hs' T.L L' D F) (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p
local notation "K" => Local p
local notation "Y" => W.obj hs' L' hc

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

theorem joint (B : Bridge hb hc hs hs' T.L L' T.shape T.rules)
    (he : B.stage = T.setup G z) (E : T.Good N G) (C : ∀ w, T.Controlled G z w) :
    Nonempty (T.Fitted B G) := by
  have hex (u v : W S) :
      ∃ A : Basis (T.Idx u v) K (Maps (Y u) (Y v)),
        Lattice (fun n => (B.stage n).basis u v) (B.limit.basis u v) (T.baseSeq G u v) A := by
    rw [he]
    exact lattice_of_bounds _ _ _ (trace_dual_vectors E C u v) (tree_vectors E C u v)
  choose A hA using hex
  exact ⟨⟨A,hA⟩⟩

end LeanK6.Simple.Data
