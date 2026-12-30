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
public import LeanK6.SphereIntegrality.NormDeformations.Measure
public import LeanK6.SphereIntegrality.IntegralModels.Passage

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

variable {Γ : Type} [Group Γ] [MulAction Γ X] {A : Γ →* Sq n K}

def act (A : Γ →* Sq n K) : Γ →* IsoMat n (Series K) :=
  ((put K n).toMonoidHom.comp A).toHomUnits

omit [IsUltrametricDist K] in
theorem act_val (A : Γ →* Sq n K) (g : Γ) : (act A g).val = put K n (A g) := rfl

def Isometric (p : X → Fin n → ℝ) (B : X → IsoMat n K) (A : Γ →* Sq n K) : Prop :=
  ∀ g x j k, ‖((B (g • x)).val * A g * ((B x)⁻¹).val) j k‖ ≤ Real.exp (p x k - p (g • x) j)

namespace Isometric

omit [IsUltrametricDist K] in
theorem forward (h : Isometric p B A) (g : Γ) (x : X) (θ : ℝ) :
    Both (p (g • x)) (p x) θ 0 (frame B (g • x) x (act A g)) := by
  rw [frame,act_val,← map_mul,← map_mul]
  exact Both.constant (h g x)

omit [IsUltrametricDist K] in
theorem range (h : Isometric p B A) (g : Γ) (x : X) (θ : ℝ) :
    Range p B θ (g • x) x 0 (act A g) :=
  ⟨h.forward g x θ,by simpa only [inv_smul_smul,map_inv] using h.forward g⁻¹ (g • x) θ⟩

omit [IsUltrametricDist K] in
theorem rev (h : Isometric p B A) (g : Γ) (x : X) (θ : ℝ) :
    Range p B θ x (g • x) 0 (act A g)⁻¹ := by
  simpa only [inv_smul_smul,map_inv] using h.range g⁻¹ (g • x) θ

theorem reach (h : Isometric p B A) (g : Γ) (b : Reach p B θ x y a U) :
    Reach p B θ (g • x) (g • y) a (act A g * U * (act A g)⁻¹) := by
  constructor
  · rw [Units.val_mul,Units.val_mul,map_mul,map_mul,b.1,mul_one,
      ← map_mul,Units.mul_inv,map_one]
  · simpa only [zero_add,add_zero] using ((h.range g x θ).mul b.2).mul (h.rev g y θ)

theorem error (h : Isometric p B A) (g : Γ) (b : Error p B x y a U V) :
    Error p B (g • x) (g • y) a (act A g * U * (act A g)⁻¹) (act A g * V * (act A g)⁻¹) := by
  simpa only [zero_add,add_zero] using (b.left (h.range g x 0)).right (h.rev g y 0)

theorem symmetry [TopologicalSpace X] (h : Isometric p B A) (g : Γ)
    {t : 0 ≤ θ} {k : ℝ} {F : Germ (estimate p B t) k}
    (e : ∀ x, ∀ᶠ y in 𝓝 x, Error p B (g • x) (g • y) k (F.F (g • x) (g • y))
      (act A g * F.F x y * (act A g)⁻¹)) :
    F.Symmetry (g • ·) (fun _ => act A g) :=
  ⟨fun b => h.reach g b,fun b => h.error g b,e⟩

end Isometric
end Tilt
end SphereIntegrality
end
