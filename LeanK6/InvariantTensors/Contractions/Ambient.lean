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

public import LeanK6.InvariantTensors.Contractions.Permutation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The integral coefficient ring and invariant polynomials (§5.3) -/
noncomputable section
namespace LeanK6.IntegralTensors
open LeanK6.GroundField LeanK6.TracePairing MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime]

theorem local_iff (x : PadicAlgCl p) :
    0 ≤ localValue p x ↔ AtLeast (finiteValue p) 0 x :=
  le_addValue_iff (finiteValue_normalized p) (finiteValue_nonarch p) x 0


namespace Orbit
variable {σ G : Type*}

def integers : ValuationSubring (PadicAlgCl p) :=
  (AddValuation.toValuation (localValue p)).valuationSubring

theorem integral_iff (x : PadicAlgCl p) :
    x ∈ integers p ↔ 0 ≤ localValue p x := Iff.rfl

abbrev Ambient (σ : Type*) := MvPolynomial σ (integers p)

def atTuple (x : σ → PadicAlgCl p) : Ambient p σ →+* PadicAlgCl p :=
  eval₂Hom (integers p).subtype x


theorem inv_prime_not_integral {p : ℕ} [hp : Fact p.Prime] : ¬ 0 ≤ localValue p (p : PadicAlgCl p)⁻¹ := by
  intro h
  have hn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv := finiteValue_normalized p
  have ht := hv.mul _ _ hn (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn,finiteValue_prime] at ht
  have hs := ((local_iff p _).mp h).resolve_left (inv_ne_zero hn)
  have h1 : finiteValue p 1 = 0 := by simpa using hv.nat 1 one_ne_zero
  linarith


variable {p}
/-- Only the underlying collection of substitutions is needed. -/
def Fixed (ρ : G → Ambient p σ →+* Ambient p σ) (P : Ambient p σ) :=
  ∀ g, ρ g P = P


end Orbit
end LeanK6.IntegralTensors
