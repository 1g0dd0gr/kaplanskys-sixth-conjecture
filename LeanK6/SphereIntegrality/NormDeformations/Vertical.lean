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
public import LeanK6.SphereIntegrality.NormDeformations.Radius
public import LeanK6.SphereIntegrality.NormDeformations.LocalSolve

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W X : Type} [TopologicalSpace X] [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ}
open Module
variable {Γ : Type} [Group Γ] [MulAction Γ X]
    {ρ : Γ →* End K W} {N : X → Bld K W n} {M : X → Model X K W n} {R : ℝ}

def linear (ρ : Γ →* End K W) (g : Γ) : W ≃ₗ[K] W :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by change ρ g * ρ g⁻¹ = 1; rw [← map_mul,mul_inv_cancel,map_one])
    (by change ρ g⁻¹ * ρ g = 1; rw [← map_mul,inv_mul_cancel,map_one])

@[instance_reducible] def normAction (ρ : Γ →* End K W) (n : ℕ) : MulAction Γ (Bld K W n) where
  smul g M := Bld.act (linear ρ g) M
  one_smul M := by
    apply Subtype.ext
    funext u
    change M.val (ρ (1:Γ)⁻¹ u) = M.val u
    rw [inv_one,map_one,one_apply_eq_self]
  mul_smul g h M := by
    apply Subtype.ext
    funext u
    change M.val (ρ (g*h)⁻¹ u) = M.val (ρ h⁻¹ (ρ g⁻¹ u))
    rw [mul_inv_rev,map_mul,mul_apply_eq_comp]

omit [TopologicalSpace X] in
theorem push_base (e : ∀ g x u, (N (g • x)).val (ρ g u) = (N x).val u) (g : Γ) (x : X) :
    N (g • x) = Bld.act (linear ρ g) (N x) := by
  apply Subtype.ext
  funext u
  obtain ⟨v,rfl⟩ := (linear ρ g).surjective u
  rw [push_val]
  exact e g x v

@[instance_reducible] def vertical (Γ X : Type) [Group Γ] [MulAction Γ X] : MulAction Γ (X × ℂ) where
  smul g z := (g • z.1,z.2)
  one_smul _ := Prod.ext (one_smul _ _) rfl
  mul_smul g h _ := Prod.ext (mul_smul g h _) rfl

attribute [local instance] vertical

theorem vertical_cont [ContinuousConstSMul Γ X] : ContinuousConstSMul Γ (X × ℂ) where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd

def height (pr : ProperOn Γ X) (co : Transversal Γ (univ : Set X)) : Height Γ (X × ℂ) where
  d z := ‖z.2‖
  cont := continuous_snd.norm
  nonneg _ := norm_nonneg _
  inv _ _ := rfl
  compact r := by
    obtain ⟨A,k,_,a⟩ := co
    refine ⟨A ×ˢ closedBall 0 r,k.prod (isCompact_closedBall _ _),?_,?_⟩
    · exact fun _ h => mem_closedBall_zero_iff.mp h.2
    · intro z hz
      obtain ⟨g,h⟩ := a z.1 (mem_univ _)
      exact ⟨g,h,mem_closedBall_zero_iff.mpr hz⟩
  proper S h := by
    apply (pr _ (h.image continuous_fst)).subset
    rintro g ⟨z,u,v⟩
    exact ⟨z.1,⟨z,u,rfl⟩,⟨g • z,v,rfl⟩⟩

structure Models (ρ : Γ →* End K W) (N : X → Bld K W n) (M : X → Model X K W n) (R : ℝ) : Prop where
  base : ∀ x, (M x).N = N
  act : ∀ g x u, (N (g • x)).val (ρ g u) = (N x).val u
  regular : ∀ x, ∀ᶠ y in 𝓝 x, (M x).Regular y
  similar : ∀ x, ∀ᶠ y in 𝓝 x, (M y).Similar (M x) y
  translate : ∀ (g : Γ) x, ((M (g • x)).pull (fun y => g • y)).Similar (M x) x
  sorted : ∀ x v, ‖v‖ < R → (M x).Sorted x v

def Good (N : X → Bld K W n) (M : X → Model X K W n) (z : X × ℂ)
    (F : X × ℂ → Bld K W n) : Prop := (M z.1).Fits z F ∧ (z.2 = 0 → F z = N z.1)

structure Solution (ρ : Γ →* End K W) (N : X → Bld K W n) (M : X → Model X K W n)
    (R : ℝ) where
  F : X × ℂ → Bld K W n
  fits : ∀ x v, ‖v‖ < R → (M x).Fits (x,v) F
  start : ∀ x, F (x,0) = N x
  act : ∀ g x v, ‖v‖ < R → ∀ u, (F (g • x,v)).val (ρ g u) = (F (x,v)).val u

theorem Models.inv [ContinuousConstSMul Γ X] (h : Models ρ N M R) :
    let _ := normAction ρ n
    Invariant Γ (Good N M) := by
  let _ := normAction ρ n
  constructor
  · rintro z F H e ⟨k,r⟩
    exact ⟨k.congr e,fun u => e.eq_of_nhds.symm.trans (r u)⟩
  · rintro g ⟨x,v⟩ F ⟨⟨A,a⟩,k⟩
    constructor
    · apply (h.translate g x).fits
      refine ⟨A.trans (linear ρ g⁻¹),?_⟩
      have c := (vertical_cont (Γ := Γ) (X := X)).continuous_const_smul g
      unfold Model.Has at a
      exact ((c.tendsto (x,v)).eventually a).mono fun z ez => congrArg (Bld.act (linear ρ g⁻¹)) ez
    · intro v₀
      change Bld.act (linear ρ g⁻¹) (F (g • (x,v))) = N x
      rw [k v₀]
      change Bld.act (linear ρ g⁻¹) (N (g • x)) = N x
      rw [← push_base h.act, inv_smul_smul]

end Tilt
end SphereIntegrality
end
