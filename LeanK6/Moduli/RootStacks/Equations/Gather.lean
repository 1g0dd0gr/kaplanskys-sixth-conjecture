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

public import LeanK6.Moduli.RootStacks.Equations.Atlas
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic
open scoped Classical

namespace Gather

variable {I J : Type} [Finite I] [Finite J]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]


theorem pi_etale {B : I → Type} [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]
    (f : ∀ i, R →ₐ[ℂ] B i) (h : ∀ i, (f i).toRingHom.Etale) :
    (AlgHom.pi f).toRingHom.Etale := by
  let (i : I) : Algebra R (B i) := (f i).toAlgebra
  have (i : I) : Algebra.Etale R (B i) := RingHom.etale_algebraMap.mp (h i)
  exact RingHom.etale_algebraMap.mpr (inferInstanceAs (Algebra.Etale R (∀ i, B i)))

omit [Finite I] in
theorem eval_localization (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]
    (i : I) :
    let := (Pi.evalAlgHom ℂ B i).toAlgebra
    IsLocalization.Away (Pi.single i 1 : ∀ a, B a) (B i) := by
  let := (Pi.evalAlgHom ℂ B i).toAlgebra
  refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
    ((Pi.evalRingHom B i).surjective)
  simp [IsIdempotentElem,← Pi.single_mul_left]

omit [Finite I] in
theorem eval_etale (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]
    (i : I) : (Pi.evalAlgHom ℂ B i).toRingHom.Etale := by
  let := (Pi.evalAlgHom ℂ B i).toAlgebra
  have := eval_localization B i
  exact RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (Pi.single i 1 : ∀ a, B a))

variable (A : I → Affine)

abbrev Product (A : I → Affine) := ∀ i, (A i).Coord

theorem present : ∃ W : Affine, Nonempty (Product A ≃ₐ[ℂ] W.Coord) := by
  have (i : I) : Algebra.FinitePresentation ℂ (A i).Coord :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FinitePresentation ℂ (Product A) := inferInstance
  exact Affine.exists_coordEquiv _

def space : Affine := (present A).choose

def equiv : Product A ≃ₐ[ℂ] (space A).Coord := Classical.choice (present A).choose_spec

def proj (i : I) : (space A).Coord →ₐ[ℂ] (A i).Coord :=
  (Pi.evalAlgHom ℂ _ i).comp (equiv A).symm.toAlgHom

def inc (i : I) : Regular (A i) (space A) := Regular.ofCoord (proj A i)

theorem inc_etale (i : I) : (inc A i).pullCoord.toRingHom.Etale := by
  rw [inc,Regular.pullCoord_ofCoord,proj]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (equiv A).symm.bijective) (eval_etale _ i)

theorem proj_apply (i : I) (q : Product A) : proj A i (equiv A q) = q i :=
  congrFun ((equiv A).symm_apply_apply q) i

theorem inc_eval (i : I) (x : (A i).Pt R) :
    Affine.evaluate ((inc A i).app x) = (Affine.evaluate x).comp (proj A i) := by
  rw [← Regular.evaluate_pullCoord,inc,Regular.pullCoord_ofCoord]

theorem inc_injective (i : I) :
    Function.Injective (fun x : (A i).Pt R => (inc A i).app x) := by
  intro x y e
  have h := congrArg Affine.evaluate e
  rw [inc_eval,inc_eval] at h
  apply (algebraPoints _ _).injective
  refine AlgHom.ext fun p => ?_
  have g := DFunLike.congr_fun h (equiv A (Pi.single i p))
  rw [AlgHom.comp_apply,AlgHom.comp_apply,proj_apply,Pi.single_eq_same] at g
  exact g

def merge {Y : Affine} (f : ∀ i, Regular (A i) Y) : Regular (space A) Y :=
  Regular.ofCoord ((equiv A).toAlgHom.comp (AlgHom.pi (fun i => (f i).pullCoord)))

theorem merge_app {Y : Affine} (f : ∀ i, Regular (A i) Y) (i : I) (x : (A i).Pt R) :
    (merge A f).app ((inc A i).app x) = (f i).app x := by
  apply (algebraPoints _ _).injective
  change Affine.evaluate _ = Affine.evaluate _
  rw [← Regular.evaluate_pullCoord,← (f i).evaluate_pullCoord,merge,
    Regular.pullCoord_ofCoord,inc_eval]
  exact AlgHom.ext fun z => congrArg (Affine.evaluate x)
    (proj_apply A i (fun j => (f j).pullCoord z))

theorem merge_etale {Y : Affine} (f : ∀ i, Regular (A i) Y)
    (h : ∀ i, (f i).pullCoord.toRingHom.Etale) : (merge A f).pullCoord.toRingHom.Etale := by
  rw [merge,Regular.pullCoord_ofCoord]
  exact RingHom.Etale.stableUnderComposition _ _ (pi_etale _ h)
    (RingHom.Etale.of_bijective (equiv A).bijective)

end Gather

end LeanK6.Divisibility.RootAlgebra
end
