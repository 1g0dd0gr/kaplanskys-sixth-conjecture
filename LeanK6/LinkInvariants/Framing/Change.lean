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

public import LeanK6.LinkInvariants.Framing.Scalar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Framing
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open scoped Kronecker Matrix
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem diagram_change {a b : Ends (Fin n)} {f g : Tangle (Fin n) a b} (h : Same f g) :
    ∃ z : K, TwistProduct ρ T hs z ∧
      Links.value (Code.simple ρ) T hs f = z • Links.value (Code.simple ρ) T hs g := by
  induction h with
  | framed e =>
    exact ⟨1,.one,by rw [one_smul]; exact value_isotopic (Code.simple ρ) T hs ρ e⟩
  | positive i o =>
    obtain ⟨z,hz,e⟩ := scalar_turn ρ T hs i o
    exact ⟨z,.positive i hz,e⟩
  | negative i o =>
    obtain ⟨z,hz,e⟩ := scalar_inverse ρ T hs i o
    exact ⟨z,.negative i hz,e⟩
  | symm _ ih =>
    obtain ⟨z,hz,e⟩ := ih
    obtain ⟨r,hr,h⟩ := hz.torsion
    have h0 : z ≠ 0 := fun he => zero_ne_one ((zero_pow hr.ne').symm.trans (he ▸ h))
    exact ⟨z⁻¹,.inv hz,by rw [e,inv_smul_smul₀ h0]⟩
  | trans _ _ ih ik =>
    obtain ⟨x,hx,e⟩ := ih
    obtain ⟨y,hy,f⟩ := ik
    exact ⟨x*y,.mul hx hy,by rw [e,f,mul_smul]⟩
  | stack _ _ ih ik =>
    obtain ⟨x,hx,e⟩ := ih
    obtain ⟨y,hy,f⟩ := ik
    refine ⟨y*x,.mul hy hx,?_⟩
    rw [Links.value,Links.value,e,f,Matrix.smul_mul,Matrix.mul_smul,mul_smul]
  | beside _ _ ih ik =>
    obtain ⟨x,hx,e⟩ := ih
    obtain ⟨y,hy,f⟩ := ik
    refine ⟨x*y,.mul hx hy,?_⟩
    rw [Links.value,Links.value,e,f,Matrix.smul_kronecker,Matrix.kronecker_smul,mul_smul]

theorem change (L M : FramedLink (Fin n)) (h : forget L = forget M) :
    ∃ z : K, TwistProduct ρ T hs z ∧
      L.value (Code.simple ρ) T hs ρ = z * M.value (Code.simple ρ) T hs ρ := by
  obtain ⟨f⟩ := L
  obtain ⟨g⟩ := M
  obtain ⟨z,hz,e⟩ := diagram_change ρ T hs (same_iff.mp h)
  exact ⟨z,hz,congrFun (congrFun e ()) ()⟩

end LeanK6.Divisibility.Framing
end
