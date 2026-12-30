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

public import LeanK6.LinkInvariants.ProjectionChange.Shears
public import LeanK6.LinkInvariants.SmoothApproximation.Orientation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Stereo
abbrev End3 := E3 →L[ℝ] E3

def convert3 : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] End3 :=
  (Matrix.toLin basis3 basis3).trans LinearMap.toContinuousLinearMap

theorem convert3_continuous : Continuous convert3 :=
  convert3.toLinearMap.continuous_of_finiteDimensional

theorem convert3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (convert3 A).toLinearMap = Matrix.toLin basis3 basis3 A := rfl

theorem convert3_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (convert3 A).toLinearMap.det = A.det := by
  rw [convert3_apply,← LinearMap.det_toMatrix basis3,LinearMap.toMatrix_toLin]

theorem convert3_one : convert3 1 = ContinuousLinearMap.id ℝ E3 := by
  apply ContinuousLinearMap.coe_injective
  rw [convert3_apply,Matrix.toLin_one]
  rfl

theorem injective_of_det {F : End3} (h : 0 < F.toLinearMap.det) : Injective F := by
  let p := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h.ne')
  intro x y u
  apply p.injective
  unfold p
  rw [LinearMap.equivOfIsUnitDet_apply,LinearMap.equivOfIsUnitDet_apply]
  exact u

theorem linear_path {F : End3} (h : 0 < F.toLinearMap.det) :
    ∃ H : unitInterval → End3, Continuous H ∧ H 0 = ContinuousLinearMap.id ℝ E3 ∧
      H 1 = F ∧ ∀ t, Injective (H t) := by
  have p : 0 < (convert3.symm F).det := by
    rwa [← convert3_det,LinearEquiv.apply_symm_apply]
  obtain ⟨A,c,b,e,q⟩ := positive_path p
  refine ⟨convert3 ∘ A,convert3_continuous.comp c,?_,?_,fun t => injective_of_det ?_⟩
  · rw [comp_apply,b,convert3_one]
  · rw [comp_apply,e,LinearEquiv.apply_symm_apply]
  rw [comp_apply,convert3_det]
  exact q t

theorem preserves_independent {A : End3} (u : Injective A) {v w : E3}
    (p : LinearIndependent ℝ ![v,w]) :
    LinearIndependent ℝ ![A v,A w] := by
  obtain ⟨d,h⟩ := linearIndependent_fin2.mp p
  exact linearIndependent_fin2.mpr ⟨fun e => d (u (e.trans (map_zero _).symm)),
    fun a e => h a (u ((map_smul A a w).trans e))⟩

end LeanK6.Divisibility.StereoChange
end

