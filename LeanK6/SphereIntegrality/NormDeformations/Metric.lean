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

public import LeanK6.SphereIntegrality.NormDeformations.Transport

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module HarmonicMaps LeanK6.PeriodMaps Harmonic

namespace Tilt
variable {Γ X K : Type} [Group Γ] [MulAction Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] {n : ℕ}

abbrev Frame (n : ℕ) (K : Type) [Field K] := Basis (Fin n) K (Fin n → K)

def basisMap (b : Frame n K) : IsoMat n K :=
  let a := Pi.basisFun K (Fin n)
  ⟨b.toMatrix a, a.toMatrix b, b.toMatrix_mul_toMatrix_flip a, a.toMatrix_mul_toMatrix_flip b⟩

omit [IsUltrametricDist K] [ProperSpace K] in
theorem basisMap_apply (b c : Frame n K) (A : Sq n K) (i j : Fin n) :
    ((basisMap b).val * A * ((basisMap c)⁻¹).val) i j =
      b.repr (Matrix.toLin' A (c j)) i := by
  let a := Pi.basisFun K (Fin n)
  have ha : A = LinearMap.toMatrix a a (Matrix.toLin' A) := by
    rw [LinearMap.toMatrix_eq_toMatrix',Matrix.toLin'_apply',Matrix.toMatrix'_mulVecLin]
  have e₁ : (basisMap b).val = LinearMap.toMatrix a b LinearMap.id := by
    rw [LinearMap.toMatrix_eq_basisToMatrix]; rfl
  have e₂ : ((basisMap c)⁻¹).val = LinearMap.toMatrix c a LinearMap.id := by
    rw [LinearMap.toMatrix_eq_basisToMatrix]; rfl
  rw [e₁,e₂]
  conv_lhs => rw [ha,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  exact LinearMap.toMatrix_apply c b (Matrix.toLin' A) i j

variable {D₀ : Elliptic.ClosedHermitianForm Γ X} [MeasurableSpace D₀.E] [BorelSpace D₀.E]
    {A : Γ →* Sq n K} (U : EMap D₀ n (operator A))

theorem frame_bound (b : X → Frame n K) (p : X → Fin n → ℝ)
    (norm : ∀ x, (U.u x).val = wnorm (b x) (p x))
    (g : Γ) (x : X) (i j : Fin n) :
    ‖((basisMap (b (g • x))).val * A g * ((basisMap (b x))⁻¹).val) i j‖ ≤
      Real.exp (p x j - p (g • x) i) := by
  rw [basisMap_apply,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  refine (coord_le _ _ _ _).trans_eq ?_
  rw [← norm]
  change (U.u (g • x)).val (operator A g (b x j)) = _
  rw [U.equi,norm,wnorm_basis]

def LocalSteps : Prop :=
  letI := D₀.top
  ∃ (b : X → Frame n K) (p : X → Fin n → ℝ) (θ : ℕ → ℝ),
    (∀ x, (U.u x).val = wnorm (b x) (p x)) ∧ Tendsto θ atTop (𝓝 0) ∧
    Nonempty (Transport A θ p (fun x => basisMap (b x)))

theorem hasTilts_of_steps [Nonempty X] (cov : Covered D₀) (t : LocalSteps U) : HasTilts A ∅ := by
  let _ := D₀.top
  let _ := D₀.conn
  let : ContinuousConstSMul Γ X := ⟨D₀.smul_cont⟩
  obtain ⟨b,p,θ,norm,ht,⟨T⟩⟩ := t
  obtain ⟨S,N,_,_,_,_,_,π,hπ⟩ := cov.2
  exact transport_tilts hπ (Classical.arbitrary X) A T ht (frame_bound U b p norm)

end Tilt
end SphereIntegrality
end
