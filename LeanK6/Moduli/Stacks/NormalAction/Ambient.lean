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

public import LeanK6.Moduli.Stacks.Uniformization.Sections
public import LeanK6.Moduli.Stacks.Orbifolds.Spheres

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


open Line
open Spheres (scale)
variable {X Γ : Type} [TopologicalSpace X] [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {S : Immersed X} (move : S.Moves Γ)

theorem rotate (u : ℂˣ) (h : ‖(u : ℂ)‖ = 1) (p : OnePoint ℂ) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ x, chi (lft (scale u p)) (scale u x) = t * chi (lft p) x := by
  have unit : conj (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul',h]; norm_num
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨(u : ℂ)⁻¹,by rw [norm_inv,h,inv_one],fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty => simp [chi,lft,det_apply]
    | coe z => simp [chi,lft,det_apply,her_apply,mul_inv_rev,mul_comm]
  | coe w =>
    refine ⟨u,h,fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      simp [chi,lft,det_apply,her_apply]
      rw [div_eq_mul_inv,mul_inv_rev,inv_eq_of_mul_eq_one_right unit,div_eq_mul_inv]
      ring
    | coe z =>
      simp [chi,lft,det_apply,her_apply]
      rw [show conj (u : ℂ) * conj w * ((u : ℂ) * z) = conj w * z from by
        linear_combination conj w * z * unit]
      ring

variable {J : Type} [Fintype J]

def permute (σ : Equiv.Perm J) (t : J → ℂ) :
    EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J :=
  ({ toFun := fun v => WithLp.toLp 2 (fun i => t i * v (σ i))
     map_add' := by intros; ext i; exact mul_add _ _ _
     map_smul' := by
       intro a v
       ext i
       change t i * (a * v (σ i)) = a * (t i * v (σ i))
       ring } : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ J).toContinuousLinearMap

theorem permute_inner (σ : Equiv.Perm J) (t : J → ℂ) (h : ∀ i, ‖t i‖ = 1)
    (x y : EuclideanSpace ℂ J) :
    Inner.inner ℂ (permute σ t x) (permute σ t y) = Inner.inner ℂ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp σ fun i =>
    Inner.inner ℂ (x i) (y i))
  change Inner.inner ℂ (t i * x (σ i)) (t i * y (σ i)) = _
  rw [RCLike.inner_apply,RCLike.inner_apply,map_mul]
  have one : t i * conj (t i) = 1 := by
    rw [Complex.mul_conj',h]; norm_num
  linear_combination y (σ i) * conj (x (σ i)) * one

omit [ContinuousConstSMul Γ X] in
include move in
theorem ambient (p : X) (g : Γ) :
    ∃ T : S.M →L[ℂ] S.M, (∀ v w, Inner.inner ℂ (T v) (T w) = Inner.inner ℂ v w) ∧
    ∀ x, S.near (g • p) (g • x) = T (S.near p x) := by
  obtain ⟨σ,u,h,r⟩ := move g
  choose t ht e using (fun i => rotate (u i) (h i) (S.y (σ i) p))
  refine ⟨permute σ t,permute_inner σ t ht,fun x => ?_⟩
  ext i
  rw [S.near_apply,r,r]
  exact e i _

end LeanK6.Divisibility.NormalAction
end

