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

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

/-- An equivariant map from the dual regular module with target expressed in diagonal
coordinates. -/
def moveNative (G : Module.End K (Dual K H))
    (hg : Equivariant (leftAction K H) (rightAction K H) G) :
    wholeLifts b hb (leftAction K H) (rightAction K H) := by
  let E := sumIso b hs
  refine ⟨E.symm.toLinearMap.comp G, ?_⟩
  intro a c
  apply LinearMap.ext
  intro v
  apply E.injective
  let z := E.symm (G v)
  change E (E.symm (G (leftAction K H a (rightAction K H c v)))) =
    E (onSum b hb a c z)
  rw [LinearEquiv.apply_symm_apply]
  have η := (LinearMap.congr_fun (sum_equivariant b hb hs a c) z).symm
  change E (onSum b hb a c z) = leftAction K H a (rightAction K H c (E z)) at η
  rw [η,show E z = G v from E.apply_symm_apply _]
  apply LinearMap.ext
  intro t
  change G (leftAction K H a (rightAction K H c v)) t = G v ((antipode K a * t)*c)
  rw [hg.1,hg.2]

variable [hd : ∀ i, NeZero (d i)]

theorem native_general_apply (G : Module.End K (Dual K H))
    (hg : Equivariant (leftAction K H) (rightAction K H) G) :
    (generalBetaEquiv b hb hs b.dualBasis (leftAction K H) (rightAction K H) (reg_comm K H)
      (moveNative b hb hs G hg)).val = close G := by
  rw [generalBetaEquiv_apply]
  apply LinearMap.ext
  intro x
  change sumIso b hs ((sumIso b hs).symm (G x)) 1 = G x 1
  rw [LinearEquiv.apply_symm_apply]

include b hb hd hs in
/-- Specialization of the representing isomorphism to the two endomorphisms in the
insertion with B = H*. -/
theorem native_B_ext_via_general {G L : Module.End K (Dual K H)}
    (hg : Equivariant (leftAction K H) (rightAction K H) G)
    (hl : Equivariant (leftAction K H) (rightAction K H) L)
    (eq : close G = close L) : G = L := by
  let E := sumIso b hs
  let g := moveNative b hb hs G hg
  let l := moveNative b hb hs L hl
  have same : g = l := by
    apply (generalBetaEquiv b hb hs b.dualBasis (leftAction K H) (rightAction K H) (reg_comm K H)).injective
    apply Subtype.ext
    exact (native_general_apply b hb hs G hg).trans (eq.trans (native_general_apply b hb hs L hl).symm)
  have sameMap := congrArg Subtype.val same
  apply LinearMap.ext
  intro x
  exact E.symm.injective (LinearMap.congr_fun sameMap x)

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
