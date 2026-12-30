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

public import LeanK6.TensorNorms.TensorWords.Operations
public import LeanK6.TensorNorms.TensorWords.Compatibility
public import LeanK6.TensorNorms.TensorWords.Minimum
public import LeanK6.TensorNorms.TensorWords.LocalCase
public import LeanK6.TensorNorms.WordNorms.Forget
public import LeanK6.Algebra.Splittings.TracePerfect

/-! # Passing the extended norms to the forgetful functor (§6.1) -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Exhaust LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p
local notation "O" => W.obj hs L hb

open LeanK6.Simple

/-- The complete family over the p-adic field stays complete over the
ultralimit field for precisely the specified coefficient embedding. -/
theorem central_of_witness {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} (ha : Fits a t)
    {h : base (PadicAlgCl p) ∘ read a = read b} (r : Witness hb hs h N) :
    ∃ Q : Central b hb N, Q.Ribbon hs := by
  obtain ⟨m,T,A,M,R⟩ := r
  have B := ChangeField.complete_of_map (base (PadicAlgCl p)) ha hb hs h A
  exact ⟨M.extend B,M.extendRibbon B R⟩

/-- For a split matrix table the required perfect pairing on H-maps
is the one computed on all multiplicity spaces. -/
theorem forget {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
    {L : S → Letter.{0} (matrixTable d) (read b)} [Fintype S] (A : Family L)
    (M : System b hb hs L N) (hM : M.Ribbon) :
    ∃ R : Forgotten b hb, (M.extend A).Controls R ∧ R.Ribbon hs := by
  have hQ := M.extendRibbon A hM
  have perfect : Central.Perfect b hb := fun U V =>
    ⟨arrows.tracePerfect U.R V.R,fun _ _ => rfl⟩
  obtain ⟨R,hR⟩ := (M.extend A).forget hQ perfect
  exact ⟨R,hR,hR.ribbon hQ⟩

end LeanK6.AllWords
