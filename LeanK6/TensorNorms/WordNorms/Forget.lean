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

public import LeanK6.TensorNorms.WordNorms.Stable
public import LeanK6.TensorNorms.WordNorms.Uniform
public import LeanK6.Algebra.Double.Split

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The §6.1 forgetful norms from central ribbon norms -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker


namespace Central.Ledger
open Wave Powering
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
    (L : Q.Ledger γ)
    {U V W Z : Letter.{0} t (read b)}

    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

def lower (hQ : Q.Ribbon hs) : Forgotten b hb where
  gauge u v := L.cost u v
  norm u v := (L.coarse hQ u v).stable_norm
  C := 42*L.C+15*L.C+42*L.C
  nonneg := by linarith only [L.pos]
  gap u v := L.all_dual hQ u v
  comp u v w := L.cost_comp hQ u v w
  tensor u v w z' := L.cost_tensor hQ u v w z'
  unit := L.cost_unit hQ

theorem controls (hQ : Q.Ribbon hs) : Q.Controls (L.lower hQ) :=
  fun u v f => L.cost_central hQ u v f

end Central.Ledger

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {Q : Central b hb N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


/-- Forgetful stabilization over arbitrary split coordinates of the source Hopf
algebra. No numerical bound on dimensions of objects occurs in the hypotheses. -/
theorem forget_of_chart {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {z : Slot (BlockIx d) → Local p} {G : Generators t (read b) (matrixTable d)}
    (γ : Block.Realizes.{0} G z) (Q : Central b hb N) (hQ : Q.Ribbon hs) (hp : Perfect b hb) :
    ∃ M : Forgotten b hb, Q.Controls M := by
  obtain ⟨L⟩ := Q.ledger γ hp
  exact ⟨L.lower hQ,L.controls hQ⟩

/-- Application of §6.1 to the split double in its given coordinates. -/
theorem forget (Q : Central b hb N) (hQ : Q.Ribbon hs) (hp : Perfect b hb) :
    ∃ M : Forgotten b hb, Q.Controls M := by
  obtain ⟨n,d,hd,e,z,γ⟩ := Block.split.{0} b hb hs
  letI := hd
  exact forget_of_chart γ Q hQ hp

end Central
end LeanK6.Power.Half.Double
