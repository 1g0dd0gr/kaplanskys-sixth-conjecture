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
public import LeanK6.SphereIntegrality.NormDeformations.Decorate
public import LeanK6.SphereIntegrality.NormDeformations.Metric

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

namespace Tilt
variable {X K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p : X → Fin n → ℝ} {B : X → IsoMat n K} {a b θ : ℝ}
    {x y z : X} {U V W : IsoMat n (Series K)}

variable {q : X → Fin n → ℝ} {C : X → IsoMat n K}

def Aligned (p : X → Fin n → ℝ) (B : X → IsoMat n K)
    (q : X → Fin n → ℝ) (C : X → IsoMat n K) : Prop :=
  ∀ x i j, ‖((C x).val * ((B x)⁻¹).val) i j‖ ≤ Real.exp (p x j - q x i)

namespace Aligned
open HarmonicMaps

theorem of_equal {b c : X → Frame n K}
    (e : ∀ x, wnorm (b x) (p x) = wnorm (c x) (q x)) :
    Aligned p (fun x => basisMap (b x)) q (fun x => basisMap (c x)) := by
  intro x i j
  rw [← mul_one (basisMap (c x)).val,basisMap_apply,Real.exp_sub,
    le_div_iff₀ (Real.exp_pos _)]
  refine (coord_le _ _ _ _).trans_eq ?_
  rw [← e,Matrix.toLin'_apply',Matrix.mulVecLin_one,LinearMap.id_apply,wnorm_basis]

omit [IsUltrametricDist K] in
theorem change_frame (B C : X → IsoMat n K) (x y : X) (U : IsoMat n (Series K)) :
    frame C x y U = put K n ((C x).val * ((B x)⁻¹).val) * frame B x y U *
      put K n ((B y).val * ((C y)⁻¹).val) := by
  unfold frame
  rw [← mul_assoc _ _ (put K n ((B y)⁻¹).val),← mul_assoc,← map_mul,
    mul_assoc _ ((B x)⁻¹).val,Units.inv_mul,mul_one,
    mul_assoc _ (put K n ((B y)⁻¹).val),← map_mul,← mul_assoc,Units.inv_mul,one_mul]

variable (h : Aligned p B q C) (f : Aligned q C p B)

omit [IsUltrametricDist K] in
include h in
theorem constant (x : X) (θ : ℝ) :
    Both (q x) (p x) θ 0 (put K n ((C x).val * ((B x)⁻¹).val)) :=
  Both.constant (h x)

include h f in
theorem both (g : Both (p x) (p y) θ a (frame B x y U)) :
    Both (q x) (q y) θ a (frame C x y U) := by
  rw [change_frame B]
  simpa only [zero_add,add_zero] using ((h.constant x θ).mul g).mul (f.constant y θ)

include h f in
theorem range (g : Range p B θ x y a U) : Range q C θ x y a U :=
  ⟨h.both f g.1,h.both f g.2⟩

include h f in
theorem reach (g : Reach p B θ x y a U) : Reach q C θ x y a U :=
  ⟨g.1,h.range f g.2⟩

include h f in
theorem error (g : Error p B x y a U V) : Error q C x y a U V := by
  rw [Error,change_frame B,change_frame B C x y V,← sub_mul,← mul_sub]
  simpa only [zero_add,add_zero] using ((h.constant x 0).1.mul g).mul (f.constant y 0).1

end Aligned
end Tilt
end SphereIntegrality
end
