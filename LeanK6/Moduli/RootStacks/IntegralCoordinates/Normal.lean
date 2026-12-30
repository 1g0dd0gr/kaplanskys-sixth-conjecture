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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Equation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)

theorem toAway_surjective : Function.Surjective (toAway p) := by
  let f := IsScalarTower.toAlgHom ℂ (MvPolynomial I ℂ) (Localization.Away p)
  have h : ((toAway p).comp (fromAway p)).comp f = f := by
    apply MvPolynomial.algHom_ext
    intro i
    have e : fromAway p (f (X i)) = variableAt p i :=
      (IsLocalization.Away.lift_eq (S := Localization.Away p) p
        (g := (aeval (variableAt p)).toRingHom) (unit p (space p).universal) (X i)).trans
        (aeval_X _ _)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,e]
    exact toAway_apply p i
  have eq : ((toAway p).comp (fromAway p)).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers p)
    exact congrArg AlgHom.toRingHom h
  exact fun x => ⟨fromAway p x, DFunLike.congr_fun eq x⟩

def awayEquiv : (space p).Coord ≃ₐ[ℂ] Localization.Away p :=
  AlgEquiv.ofBijective (toAway p) ⟨toAway_injective p,toAway_surjective p⟩

theorem normal_zero (R : Type) [CommRing R] [Subsingleton R] : IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).mpr fun _ => ⟨0,Subsingleton.elim _ _⟩

omit [Fintype I] in
theorem normal_away : IsIntegrallyClosed (Localization.Away p) := by
  by_cases hp : p = 0
  · have : Subsingleton (Localization.Away p) :=
      IsLocalization.subsingleton (M := Submonoid.powers p) ⟨1, (pow_one p).trans hp⟩
    exact normal_zero _
  · exact isIntegrallyClosed_of_isLocalization _ (Submonoid.powers p)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp)

theorem normal : IsIntegrallyClosed (space p).Coord := by
  let := normal_away p
  exact IsIntegrallyClosed.of_equiv (awayEquiv p).symm.toRingEquiv

theorem face_normal (s : Set I) : IsIntegrallyClosed ((space p).Coord ⧸ faceIdeal p s) := by
  let : IsIntegrallyClosed (face p s).Coord := normal _
  exact IsIntegrallyClosed.of_equiv (quotientEquiv p s).symm.toRingEquiv

end Principal

open Moduli Moduli.Tree

namespace Slice
variable {m : ℕ}

theorem seam_normal (T : Tree m) (r : ℕ) (D : Cut m) :
    IsIntegrallyClosed (Ring T r ⧸ seamIdeal T r D) := by
  by_cases h : D.val ∈ T.vertices
  · have e : seamIdeal T r D = divisorIdeal (D.strand h) r := seam_node (D.strand h) r
    rw [e,divisor_eq]
    exact Principal.face_normal _ _
  · have : Subsingleton (Ring T r ⧸ seamIdeal T r D) :=
      Ideal.Quotient.subsingleton_iff.mpr (seam_off _ _ h)
    exact Principal.normal_zero _

end Slice

end LeanK6.Divisibility.RootAlgebra
end
