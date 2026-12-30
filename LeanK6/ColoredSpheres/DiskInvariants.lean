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

public import LeanK6.Algebra.GroundFieldReduction
public import LeanK6.ColoredSpheres.InvariantHomology.HomologyBound

@[expose] public section

/-!
# Lemma 3.4 and Proposition 3.5 for the algebra of disk braid coinvariants

K is the category of modules over D(H) ⊗ D(H)-type doubles: J is a semisimple Hopf
algebra with simple modules X_i (given by e : J ≃ ∏ Mat_{d i}) and a factorizable
R-matrix T, the colors are the simple objects Q_i = X_i ⊠ X_i^*, whose sum is Q = J,
and B = `DiskAlg` is the algebra of disk braid coinvariants of §3.3. R is any
commutative algebra identified with B^J, and a = `Selection.full` is the ideal spanned
by the R_β for which every β_i > 0.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace LeanK6.Statements
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.Selection LeanK6.PeriodMaps.Unpack
universe u v
variable {k : Type u} {J : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
local notation "D" => J ⊗[k] J
local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣
/-- Proposition 3.3 for the algebra of disk braid coinvariants. -/
theorem disk_finite
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) : Algebra.FiniteType k R ∧ Module.Finite R B :=
  _root_.Divisibility.InvariantHomology.disk_finite e T hs R hinj hinv hall

/- **Lemma 3.4.** Let m be a maximal ideal of R with a ⊄ m, R' = R_m, B' = B_m.
The generators induce an isomorphism R' ⊗ Q → B', r ⊗ x ↦ r x, of R'-modules,
and B' is separable over R'. -/
export _root_.Divisibility.InvariantHomology (lemma_3_4)

open scoped LeanK6.ColoredSpheres.Bar

/-- In high multidegree every Hochschild class comes from HH₃(R,B). -/
theorem high_range (ht : Function.Surjective (T.doubled hs).drinfeld)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Module.Finite R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) :
    ∃ N, ∀ α : Fin n → ℕ, (∀ i, N ≤ α i) → ∀ z : targetCycles k B 3,
      concentrated C 𝓣 α z.val → toClass k R B z ∈ LinearMap.range (centralMap k R B 3) :=
  _root_.Divisibility.InvariantHomology.high_range e T hs ht R hinj hinv hall

/- **Proposition 3.5.** U = Coker(HH₃(R,B) → HH₃(B,B)) is a finite multigraded
R-module, i.e. U is the direct sum of the U_α and R_α U_β ⊂ U_{α+β}, and U_α = 0 when all α_i ≫ 0. -/
export _root_.Divisibility.InvariantHomology (proposition_3_5)

end LeanK6.Statements
