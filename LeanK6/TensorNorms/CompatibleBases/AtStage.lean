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

public import LeanK6.TensorNorms.CompatibleBases.Trivalent
public import LeanK6.TensorNorms.TensorTrees.Tags
public import LeanK6.TensorNorms.TensorTrees.Steps
public import LeanK6.TensorNorms.SimpleObjects.Package

/-! # The tree decomposition attached to each finite system -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open LeanK6.Tree LeanK6.Structure LeanK6.Rigidity
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

def setup (n : ℕ) : Setup hb hs T.L T.shape T.rules where
  legal := T.legal
  family := T.family
  inv := T.star_star
  eta := T.eta
  q := T.q
  tri := T.tri G z n
  hu a c d i := by
    rw [tri,T.inBasis_u]
    exact (T.selected G z n a c d i).property
  hp := T.inBasis_p_mem (T.selected G z n)
  z a := z a n

theorem stage_tags (n : ℕ) : (T.setup G z n).tags = T.tags := by
  have hu : (T.setup G z n).up = T.up := by
    funext m
    cases m <;> rfl
  have hp : (T.setup G z n).down = T.down := by
    funext m
    cases m <;> rfl
  rw [Setup.tags,hu,hp]
  rfl

abbrev slots (u : W S) := copies T.shape T.rules u
abbrev tree (n : ℕ) (u : W S) := (T.setup G z n).atWord u

def Controlled (u : W S) : Prop :=
  ∀ a (i : (T.slots u).I a),
    T.Bound G (.atom a) u (fun n => (z a n : k) • (T.tree G z n u).u a i) ∧
    T.Bound G u (.atom a) (fun n => (↑((z a n)⁻¹) : k) • (T.tree G z n u).p a i)

 
end LeanK6.Simple.Data
