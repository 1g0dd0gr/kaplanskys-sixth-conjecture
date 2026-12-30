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

public import LeanK6.Divisibility.DiagonalObject.SurfaceGeneral

@[expose] public section
noncomputable section
set_option maxRecDepth 5200
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open scoped Matrix TensorProduct DirectSum

variable {K H R I : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup R] [Module K R] [Fintype I] [DecidableEq I]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))
variable (A B : H →ₐ[K] End K R)

/-- Transport the target to the diagonal sum, keeping the two actions on the source fixed. -/
def moveToSum (G : R →ₗ[K] Dual K H) (hG : Equivariant A B G) :
    wholeLifts b hb A B := by
  let E := sumIso b hs
  refine ⟨E.symm.toLinearMap.comp G, ?_⟩
  intro a c
  apply LinearMap.ext
  intro v
  apply E.injective
  let z := E.symm (G v)
  change E (E.symm (G (A a (B c v)))) = E (onSum b hb a c z)
  rw [LinearEquiv.apply_symm_apply]
  have η := (LinearMap.congr_fun (sum_equivariant b hb hs a c) z).symm
  change E (onSum b hb a c z) = leftAction K H a (rightAction K H c (E z)) at η
  rw [η,show E z = G v from E.apply_symm_apply _]
  apply LinearMap.ext
  intro t
  change G (A a (B c v)) t = G v ((antipode K a * t)*c)
  rw [hG.1,hG.2]

variable [hd : ∀ i, NeZero (d i)]

theorem betaOfMoveToSum (e : Basis I K R) (ab : ∀ a c, Commute (A a) (B c))
    (G : R →ₗ[K] Dual K H) (hG : Equivariant A B G) :
    (generalBetaEquiv b hb hs e A B ab (moveToSum b hb hs A B G hG)).val = close G := by
  rw [generalBetaEquiv_apply]
  apply LinearMap.ext
  intro x
  change sumIso b hs ((sumIso b hs).symm (G x)) 1 = G x 1
  rw [LinearEquiv.apply_symm_apply]

include b hb hs hd in
theorem beta_detect (e : Basis I K R) (ab : ∀ a c, Commute (A a) (B c))
    {G L : R →ₗ[K] Dual K H} (hG : Equivariant A B G) (hL : Equivariant A B L)
    (eq : close G = close L) : G = L := by
  let E := sumIso b hs
  let g := moveToSum b hb hs A B G hG
  let l := moveToSum b hb hs A B L hL
  have same : g = l := by
    apply (generalBetaEquiv b hb hs e A B ab).injective
    apply Subtype.ext
    exact (betaOfMoveToSum b hb hs A B e ab G hG).trans
      (eq.trans (betaOfMoveToSum b hb hs A B e ab L hL).symm)
  have sameMap := congrArg Subtype.val same
  apply LinearMap.ext
  intro x
  exact E.symm.injective (LinearMap.congr_fun sameMap x)

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
