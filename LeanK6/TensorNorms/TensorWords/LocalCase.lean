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

public import LeanK6.TensorNorms.TensorWords.System
public import LeanK6.Algebra.ScalarExtension.OfMap
public import LeanK6.TensorNorms.FiniteSubsets.Bundle

/-! # The common scalar extension used in §§5.4 and 7 -/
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

open LeanK6.Simple LeanK6.ChangeField

section
variable {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J}

/-- The chosen simple letters live over the algebraic closure of the p-adics.
The norm system lives over the field of ultralimits. -/
def Witness (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (h : base (PadicAlgCl p) ∘ read a = read b) (N : ℕ) : Prop :=
  ∃ (m : ℕ) (L : Fin m → Letter.{0} t (read a)), Family L ∧
    ∃ M : System b hb hs (fun i => send (base (PadicAlgCl p)) h (L i)) N, M.Ribbon

/-- Exact compatibility of the inverse pairing multiplier with constant sequences. -/
theorem valuation_square (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ν p ((N : Local p)^2) = localValue p ((N : PadicAlgCl p)^2) := by
  rw [← ν_base, map_pow (base (PadicAlgCl p)), map_natCast (base (PadicAlgCl p))]

theorem trace_gap_exponent (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ν p ((N : Local p)^2) = ν p (N : Local p) + ν p (N : Local p) := by
  rw [pow_two,AddValuation.map_mul]

end

/-- The implication proved by simultaneous norms. -/
def Simultaneous : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
    {J H : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J] [Ring H] [HopfAlgebra (Local p) H]
    (a : Basis ι (PadicAlgCl p) J) (ha : Fits a t)
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (b : Basis ι (Local p) H) (hb : Fits b t)
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (h : base (PadicAlgCl p) ∘ read a = read b) (N : ℕ),
    N ≠ 0 → Legal a ha hsa → Legal b hb hsb → AllContractions (b:=a) (hb:=ha) hsa N →
    Witness hb hsb h N

/-- The specialized input to §7, using the same split rational-algebraic
table before and after embedding the coefficients. -/
def LocalCase : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {J H : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J] [Ring H] [HopfAlgebra (Local p) H]
    (a : Basis (BlockIx d) (PadicAlgCl p) J) (_ha : Fits a (matrixTable d))
    (_hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (h : base (PadicAlgCl p) ∘ read a = read b)
    (y : Slot (BlockIx d) → AlgebraicClosure ℚ),
    Valid (matrixTable d) y → read a = localEmbedding p ∘ y →
    ∀ N : ℕ, N = Fintype.card (BlockIx d) → Witness hb hsb h N

/-- The finite tests from §5.2. -/
def Tests : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {J H : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J] [Ring H] [HopfAlgebra (Local p) H]
    (a : Basis (BlockIx d) (PadicAlgCl p) J) (ha : Fits a (matrixTable d))
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))),
    base (PadicAlgCl p) ∘ read a = read b →
    ∀ y : Slot (BlockIx d) → AlgebraicClosure ℚ,
    Valid (matrixTable d) y → read a = localEmbedding p ∘ y →
    Legal a ha hsa ∧ Legal b hb hsb ∧
      AllContractions (b:=a) (hb:=ha) hsa (Fintype.card (BlockIx d))

theorem local_of_tests (s : Simultaneous) (t : Tests) : LocalCase := by
  intro p hp n d hd J H rj aj rh ah a ha hsa b hb hsb h y hy hread N hn
  subst N
  have ne : Nontrivial J := by
    refine ⟨1,0,fun e => ?_⟩
    have k := congrArg (Bialgebra.counitAlgHom (PadicAlgCl p) J) e
    rw [map_one,map_zero] at k
    exact one_ne_zero k
  have nz := (Fintype.card_pos_iff.mpr a.index_nonempty).ne'
  obtain ⟨la,lb,hc⟩ := t a ha hsa b hb hsb h y hy hread
  exact s a ha hsa b hb hsb h _ nz la lb hc

end LeanK6.AllWords
