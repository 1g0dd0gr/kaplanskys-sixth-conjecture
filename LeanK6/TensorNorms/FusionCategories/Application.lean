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
public import LeanK6.TensorNorms.FusionCategories.Recover
public import LeanK6.TensorNorms.FusionCategories.Duals

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

open CategoryTheory.Limits LeanK6.Ultra LeanK6.Orthogonal

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {S : Type} [Fintype S] {A : S → Letter.{0} t (read b)}
  (hA : Simple.Family A) [HasFiniteBiproducts (Center (RepCat (Local p) H))]
  (D : TwoSided (Center (RepCat (Local p) H))) {N : ℕ} (Q : Central b hb N)

local notation "K" => Local p
local notation "T" => simples b hb hs hA
local notation "ℱ" => F (Local p) H
local notation "R" => realize b hb hs
local notation "J" => chart b hb hs hA D
local notation "𝓘" => present b hb hs hA D

open LeanK6.Statements.Lifting
open LeanK6.TraceBounds.Center (dual)

def LiftAt (M : Forgotten b hb) {P : Letter.{0} t (read b)} (u : Form b hb P) : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (Z : Action t K B)
    (q : Matrix B P.V K) (h : q ∈ arrows P.R Z) (hq : Function.Surjective q.mulVecLin)
    (ε : ℝ) (_hε : 0 < ε),
    ∃ (Y : Letter.{0} t (read b)) (y : Form b hb Y)
      (a : arrows Y.R (P.R.tensor (read_valid b hb) (dual b hb P.R)))
      (ht : LinearMap.range a.val.mulVecLin ≤ subT q),
      M.gauge y .unit ⟨ellBar hq a.val ht,ellBar_arrow b hb hq h a.property ht⟩ <
        M.gauge y (u.tensor (u.dual hs)) a + (ε : WithTop ℝ)

def Lifts (M : Forgotten b hb) : Prop :=
  ∀ {P : Letter.{0} t (read b)} (u : Form b hb P), LiftAt hs M u

include hA in
theorem from_general [FiniteDimensional K H] [IsSemisimpleRing H]
    (hd : Dominant ℱ) (hD : D.Spherical ℱ) (hQ : Q.Ribbon hs) :
    ∃ M : Forgotten b hb, Q.Controls M ∧ Lifts hs M := by
  obtain ⟨E,lift⟩ := norms_with_lifts hd hD (integral hs hA D Q hD hQ)
  refine ⟨output E,controls E,?_⟩
  have allWords (u : Words t b) : LiftAt hs (output E) (R u).2 := by
    intro B _ _ _ Z q h hq ε hε
    let q' := quotient (J u) Z q h
    have hn : ¬ IsZero (rep b hb Z) := (RepCat.nonzero_iff _).mpr (inferInstanceAs (Nonempty B))
    have hepi : Epi q' := RepCat.epi_of_surjective q' (onto (J u) Z q h hq)
    obtain ⟨y,τ,τbar,⟨hτ,hlt⟩,_⟩ := lift u (B := rep b hb Z) q' hn hepi ε hε
    let l := τbar ≫ ScalarLift.scalar u («T» := T) (D := D) (F := ℱ) q' hn hepi
    have hT := (ScalarLift.factor_iff u («T» := T) (D := D) (F := ℱ) q' hn hepi τ l).mp
      ⟨τbar,hτ,rfl⟩
    obtain ⟨a,rfl⟩ := (toC (J y) (J (u.tensor u.dual))).surjective τ
    obtain ⟨ht,he⟩ := recover hs D (J u) (J y) Z q h hq a l hT
    refine ⟨(R y).1,(R y).2,a,ht,?_⟩
    refine lt_of_eq_of_lt ?_ (hlt.trans_eq (congrArg (· + (ε : WithTop ℝ))
      (gauge_at E y (u.tensor u.dual) a).symm))
    exact (gauge_at E y .unit _).trans (congrArg (E.s y .unit) he)
  have all (x : PresentedWord b hb) : LiftAt hs (output E) x.2 := by
    obtain ⟨u,rfl⟩ := (presentation b hb hs hA D).surjective x
    exact allWords u
  exact fun {_} u => all ⟨_,u⟩

include hA in
omit [HasFiniteBiproducts (Center (RepCat (Local p) H))] in
theorem apply_to_center (hQ : Q.Ribbon hs)
    {m : ℕ} {s : Fin m → ℕ} (e : H ≃ₐ[K] SplitAlg K s)
    (hd : Dominant ℱ := dominant b hb hs e) :
    ∃ M : Forgotten b hb, Q.Controls M ∧ Lifts hs M := by
  have : FiniteDimensional K H := Module.Finite.of_basis b
  have : IsSemisimpleRing H := semisimple e
  have : HasFiniteBiproducts (Center (RepCat K H)) := finiteSums b hb hs
  exact from_general hs hA (duals b hb hs) Q
    hd (spherical b hb hs) hQ

end LeanK6.Divisibility.General
