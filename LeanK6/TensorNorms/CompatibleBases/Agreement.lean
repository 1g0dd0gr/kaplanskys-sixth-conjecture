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

public import LeanK6.TensorNorms.CompatibleBases.Model
public import LeanK6.TensorNorms.CompatibleBases.Tags
public import LeanK6.TensorNorms.CompatibleBases.Joint

/-! # Identification of the limiting ribbon category for every word -/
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

variable {T} (h : Ultra.base (PadicAlgCl p) ∘ read b = read c) (legal : Legal c hc hs')
    (A : T.Model N)

def Model.bridge (A : T.Model N)
    (h : Ultra.base k ∘ read b = read c) (legal : Legal c hc hs') :
    Bridge hb hc hs hs' T.L (T.changedLabels (Ultra.base k) h) T.shape T.rules where
  stage := T.setup A.G A.z
  limit := T.extendedSetup (Ultra.base k) h legal A.g A.hg
  x := T.entries A.G A.z
  y := A.y
  finite n := by
    unfold Setup.Displays
    rw [T.stage_tags]
    exact T.displays_n A.G A.z n
  infinite := by
    unfold Setup.Displays
    rw [T.extended_tags]
    exact A.display
  converges := A.lim

theorem Model.fitted_of_bound
    (C : ∀ w, T.Controlled A.G A.z w) : Nonempty (T.Fitted (A.bridge h legal) A.G) :=
  T.joint A.G A.z (A.bridge h legal) rfl A.good C

end LeanK6.Simple.Data
