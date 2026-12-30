/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The counit of free-module / invariant-space adjunction is an isomorphism at maximal dimension.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Bound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace RightAction
variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

/-- The action on a right translate of a fixed vector. -/
theorem fixed_action (x : invSpace α) (a : A) (g : J) :
    α g (M.act x.val a) = M.act x.val (ρ g a) := by
  have h := congrArg ((M.act x.val).comp (acts ρ a)) (sum_counit_smul (ℛ k g))
  simp only [LinearMap.comp_apply,map_sum,map_smul,acts_apply] at h
  rw [M.compat,← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [x.property _,map_smul,LinearMap.smul_apply]

/-- The counit sends x ⊗ a to x ⋅ a. -/
def evaluation : invSpace α ⊗[k] A →ₗ[k] U :=
  TensorProduct.lift (M.act.comp (invSpace α).subtype)

theorem evaluation_tmul (x : invSpace α) (a : A) :
    M.evaluation (x ⊗ₜ[k] a) = M.act x.val a := by
  rw [evaluation,TensorProduct.lift.tmul]; rfl

variable {ι : Type*} [Fintype ι] (e : Basis ι k A) (d : ι → A)
  (hd : ∀ i x, reg k A (d i*x) = e.repr x i)
  (E : Integral k J)

/-- Project to invariants using the normalized left integral. -/
def project (α : J →ₐ[k] Module.End k U) : U →ₗ[k] invSpace α :=
  (α E.e).codRestrict _ (fun x g => by
    change (α g * α E.e) x = counit (R:=k) g • α E.e x
    rw [← map_mul,E.left,map_smul,LinearMap.smul_apply])

/-- Explicit inverse using the Haar projection and a trace-dual basis. -/
def coefficients : U →ₗ[k] invSpace α ⊗[k] A :=
  reg k A 1 • ∑ i, (((TensorProduct.mk k (invSpace α) A).flip (e i)).comp
    (project E α)).comp (M.act.flip (d i))

theorem coefficients_apply (z : U) :
    M.coefficients e d E z =
    reg k A 1 • ∑ i, (project E α (M.act z (d i))) ⊗ₜ[k] e i := by
  simp only [coefficients,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.flip_apply,TensorProduct.mk_apply]

variable [CharZero k] [Nontrivial A] [Module.Finite k A]
  (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))

include H hs hd in
/-- Connectedness gives injectivity even without maximality. -/
theorem coefficients_evaluation (z : invSpace α ⊗[k] A) :
    M.coefficients e d E (M.evaluation z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x a =>
    have h (i : ι) : project E α (M.act (M.act x.val a) (d i)) =
        ((reg k A 1)⁻¹ * e.repr a i) • x := by
      apply Subtype.ext
      change α E.e (M.act (M.act x.val a) (d i)) = _ • x.val
      rw [M.assoc,M.fixed_action x,haar_formula ρ H.mult hs H.connected E.e E.eps E.left,
        reg_comm k a,hd,map_smul,M.unit]
    have h1 := reg_idempotent_ne_zero k (1:A) one_ne_zero (one_mul _)
    rw [evaluation_tmul,coefficients_apply,Finset.smul_sum]
    simp only [h,← TensorProduct.smul_tmul',smul_smul,← mul_assoc,mul_inv_cancel₀ h1,
      one_mul,← TensorProduct.tmul_smul,← TensorProduct.tmul_sum,e.sum_repr]

variable [IsAlgClosed k] [Module.Finite k J] [IsSemisimpleRing J]
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

include H hs ht maximal hd in
theorem evaluation_coefficients (hM : M.Local T) (z : U) :
    M.evaluation (M.coefficients e d E z) = z := by
  rw [coefficients_apply,map_smul,map_sum]
  simp only [evaluation_tmul]
  exact M.haar_decomposition H hs ht maximal e d hd E hM z

include H hs ht maximal in
theorem evaluation_bijective (hM : M.Local T) : Function.Bijective M.evaluation := by
  let e := Module.finBasis k A
  obtain ⟨d,hd⟩ := H.trace_basis e
  obtain ⟨E⟩ := exists_integral (K:=k) (H:=J)
  exact ⟨Function.LeftInverse.injective (M.coefficients_evaluation e d hd E H hs),
    Function.RightInverse.surjective (M.evaluation_coefficients e d hd E H hs ht maximal hM)⟩

/-- Every local right module over a maximal connected étale algebra
is canonically the free module on its space of invariants. -/
def evalEquiv (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))
    (ht : Function.Surjective T.drinfeld) (maximal : finrank k J ≤ (finrank k A)^2)
    (hM : M.Local T) : (invSpace α ⊗[k] A) ≃ₗ[k] U :=
  LinearEquiv.ofBijective M.evaluation (M.evaluation_bijective H hs ht maximal hM)

end RightAction
end Divisibility.InvariantHomology
