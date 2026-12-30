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

public import LeanK6.Moduli.RootStacks.Equations.ChartRing
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def variableAt (i : I) : (space p).Coord := read p (space p).universal i

theorem evaluate_variable (x : (space p).Pt R) (i : I) :
    Affine.evaluate x (variableAt p i) = read p x i :=
  Affine.evaluate_coord _ _

theorem ext_read {f g : (space p).Coord →ₐ[ℂ] R}
    (h : ∀ i, f (variableAt p i) = g (variableAt p i)) : f = g :=
  Affine.coord_ext (read_injective p (funext h))

def toAway : (space p).Coord →ₐ[ℂ] Localization.Away p :=
  Affine.evaluate (ofUnit p (fun i => algebraMap (MvPolynomial I ℂ) (Localization.Away p) (X i)) (by
    change IsUnit (aeval (fun i => (IsScalarTower.toAlgHom ℂ (MvPolynomial I ℂ) (Localization.Away p)) (X i)) p)
    rw [← comp_aeval_apply,aeval_X_left_apply]
    exact IsLocalization.Away.algebraMap_isUnit p))

theorem toAway_apply (i : I) : toAway p (variableAt p i) =
    algebraMap (MvPolynomial I ℂ) (Localization.Away p) (X i) := evaluate_variable _ _ _

def fromAway : Localization.Away p →ₐ[ℂ] (space p).Coord :=
  IsLocalization.Away.liftAlgHom p (f := aeval (variableAt p)) (unit p (space p).universal)

theorem toAway_injective : Function.Injective (toAway p) := by
  apply Function.LeftInverse.injective (g := fromAway p)
  have eq : (fromAway p).comp (toAway p) = AlgHom.id ℂ _ := by
    apply ext_read
    intro i
    rw [AlgHom.comp_apply,toAway_apply]
    exact (IsLocalization.Away.lift_eq (S := Localization.Away p) p
      (g := (aeval (variableAt p)).toRingHom) (unit p (space p).universal) (X i)).trans
      (aeval_X _ _)
  exact fun x => DFunLike.congr_fun eq x

theorem reduced : IsReduced (space p).Coord :=
  isReduced_of_injective (toAway p) (toAway_injective p)

theorem regular (i : I) : variableAt p i ∈ nonZeroDivisors (space p).Coord := by
  have h : toAway p (variableAt p i) ∈ nonZeroDivisors (Localization.Away p) := by
    rw [toAway_apply]
    apply IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers p) (Localization.Away p)
    exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero i)
  have ht (z : (space p).Coord) (e : variableAt p i * z = 0) : z = 0 := by
    apply toAway_injective
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff.mp h).1 _ (by rw [← map_mul,e,map_zero])
  exact mem_nonZeroDivisors_iff.mpr ⟨ht,fun z e => ht z ((mul_comm _ _).trans e)⟩

end Principal

end LeanK6.Divisibility.RootAlgebra
end
