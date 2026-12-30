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

public import LeanK6.TensorNorms.CompatibleBases.AtStage
public import LeanK6.TensorNorms.CompatibleBases.Weights
public import LeanK6.TensorNorms.CompatibleBases.Stream

/-! # A single limiting trivalent basis and the finite bases -/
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
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p


open LeanK6.Structure
open LeanK6.Ultra LeanK6.Fusion LeanK6.Rigidity

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

def entries (n : ℕ) : T.shape.Entry T.rules → k :=
  transformed T.rules.n T.shape.src T.shape.tgt T.tuple (T.gauge (T.selected G z n))

theorem displays_n (n : ℕ) : Display T.tags (T.tri G z n) (T.entries G z n) :=
  T.displays.move _ (T.gauge_valid _)

variable (N)

/-- The finite lattice bases, simultaneous choice of comparison scalars
and the trivalent basis realizing the limiting tuple. -/
structure Model where
  hN : N ≠ 0
  G : ℕ → T.Stage
  good : T.Good N G
  z : S → ℕ → kˣ
  weights : T.Weights G z
  g : GaugeIndex T.rules.n → Local p
  hg : IsGauge T.rules.n g
  y : T.shape.Entry T.rules → Local p
  display : Display (T.tags.extend (base k)) ((extendTrivalent (base k) T.trivalent).rebase g hg) y
  lim : ∀ i, Lim (fun n => T.entries G z n i) (y i)

end LeanK6.Simple.Data
