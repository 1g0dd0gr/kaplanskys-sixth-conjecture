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

public import LeanK6.InvariantTensors.TensorLattice.Words.Bends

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


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

theorem good_byStages [DecidableEq S] :
    Robust T N fun G => T.Good N (lifts T G) := by
  have h := Robust.all fun u => cap T N u
  have h := (Robust.all fun u => capLeft T N u).both h
  have h := (Robust.all fun u => cupLeft T N u).both h
  have h := (Robust.all fun u => cup T N u).both h
  have h := (Robust.all fun u => Robust.all fun v => unbraid T N u v).both h
  have h := (Robust.all fun u => Robust.all fun v => braid T N u v).both h
  have h := (Robust.all fun u => pivotInv T N u).both h
  have h := (Robust.all fun u => pivot T N u).both h
  have h := (dunitInv T N).both h
  have h := (dunit T N).both h
  have h := (Robust.all fun u => Robust.all fun v => reverseInv T N u v).both h
  have h := (Robust.all fun u => Robust.all fun v => reverse T N u v).both h
  have h := (Robust.all fun u => runitInv T N u).both h
  have h := (Robust.all fun u => runit T N u).both h
  have h := (Robust.all fun u => lunitInv T N u).both h
  have h := (Robust.all fun u => lunit T N u).both h
  have h := (Robust.all fun u => Robust.all fun v => Robust.all fun w => assocInv T N u v w).both h
  have h := (Robust.all fun u => Robust.all fun v => Robust.all fun w => assoc T N u v w).both h
  have h := (Robust.all fun m : ℕ => Robust.all fun u : Fin m → W S =>
    Robust.all fun i => proj T N u i).both h
  have h := (Robust.all fun m : ℕ => Robust.all fun u : Fin m → W S =>
    Robust.all fun i => inc T N u i).both h
  have h := (Robust.all fun u => ident T N u).both h
  have h := (inverses_ok T N).both h
  have h := (pairs_ok T N).both h
  have h := (tensors_ok T N).both h
  have h := (composition_ok T N).both h
  refine h.imp fun G hG => ?_
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩ := hG
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩

end LeanK6.Divisibility.SimpleWords
