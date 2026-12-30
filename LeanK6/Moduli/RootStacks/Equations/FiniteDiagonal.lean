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

public import LeanK6.Moduli.RootStacks.Equations.Valuative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Affine

theorem finite_of_valuations {X Y : Affine} (f : Regular X Y)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] (O : ValuationSubring K)
      [Algebra ℂ O] [IsScalarTower ℂ O K] (a : X.Pt K) (y : Y.Pt O), f.app a = generic O y →
        ∃ z : X.Pt O, generic O z = a) : f.IsFinite := by
  let := f.pullCoord.toRingHom.toAlgebra
  have : IsScalarTower ℂ Y.Coord X.Coord :=
    IsScalarTower.of_algebraMap_eq fun c => (f.pullCoord.commutes c).symm
  apply RingHom.IsIntegral.to_finite _
    (Algebra.FiniteType.of_restrictScalars_finiteType ℂ Y.Coord X.Coord)
  intro q
  apply integral_of_valuations (A := Y.Coord) q
  intro K _ _ g O hg
  let a := Affine.push g X.universal
  have e : g = evaluate a := coord_ext (push_evaluate a).symm
  have b (p : Y.Coord) : evaluate (f.app a) p ∈ O := by
    rw [← f.evaluate_pullCoord,← e]
    exact hg p
  have hc (c : ℂ) : algebraMap ℂ K c ∈ O := by
    simpa only [AlgHom.commutes] using b (algebraMap ℂ Y.Coord c)
  let := integralAlgebra O hc
  let := integralTower O hc
  obtain ⟨y,hy⟩ := (generic_iff O (f.app a)).mpr
    (fun i => by simpa only [evaluate_coord] using b (Y.universal.val i))
  obtain ⟨z,hz⟩ := h K O a y hy.symm
  rw [e,← hz,generic,← comp_evaluate]
  exact (evaluate z q).property

theorem finite_diagonal [Fact (2 ≤ m)] (T U : Tree m) (r : ℕ) [NeZero r] :
    ((source T U r).pair (target T U r)).IsFinite := by
  apply finite_of_valuations
  intro K _ _ O _ _ a y h
  rw [Regular.pair_app] at h
  obtain ⟨b,⟨_,_,e⟩,_⟩ := valuative_diagonal O (left y) (right y) a
    (congrArg left h) (congrArg right h)
  exact ⟨b,e⟩

end LeanK6.Divisibility.RootAlgebra
end
