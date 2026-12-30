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

public import LeanK6.TensorNorms.WordNorms.Forget
public import LeanK6.Algebra.Double.Split
public import LeanK6.TensorNorms.FusionNorms.Stable
public import LeanK6.TensorNorms.FusionNorms.Uniform
public import LeanK6.TensorNorms.FusionCategories.Coordinates

@[expose] public section

/-!
# Norm inequalities for the forgetful functor in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker


namespace Central.Ledger
open Wave Powering
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    (L : Q.Ledger)
    {U V W Z : Letter.{0} t (read b)}

    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

def lower (hQ : Q.Ribbon hs) : Forgotten b hb Λ where
  gauge u v := coordCost Q u v
  norm u v := by
    simp only [coordCost_eq L hQ]
    exact stable_mixed L hQ u v
  C := 99*L.C
  nonneg := by linarith only [L.pos]
  gap u v := coordCost_gap L hQ u v
  comp u v w := by
    simp only [coordCost_eq L hQ]
    exact L.cost_comp hQ u v w
  tensor u v w z' := by
    simp only [coordCost_eq L hQ]
    exact L.cost_tensor hQ u v w z'
  unit := by
    simp only [coordCost_eq L hQ]
    exact L.cost_unit hQ

theorem controls (hQ : Q.Ribbon hs) : Q.Controls (L.lower hQ) :=
  fun u v f => coordCost_central L hQ u v f

end Central.Ledger

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


/-- §6.1 for a general K: norms s on the morphisms in C between words, with s(F(a)) ≥ r(a). -/
theorem forget (Q : Central 𝓚 N) (hQ : Q.Ribbon hs) (hp : Perfect b hb) :
    ∃ M : Forgotten b hb Λ, Q.Controls M := by
  obtain ⟨L⟩ := Q.ledger hp
  exact ⟨L.lower hQ,L.controls hQ⟩

end Central
end LeanK6.Power.Half.Double.Fus
