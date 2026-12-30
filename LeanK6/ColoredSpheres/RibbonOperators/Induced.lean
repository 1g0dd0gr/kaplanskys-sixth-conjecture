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

public import LeanK6.ColoredSpheres.RibbonOperators.Down

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Descent of a Hopf action and braided commutativity -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

variable {F : Type*} [Ring F] [Algebra k F] (σ : J →ₐ[k] Module.End k F)
  (q : F →ₐ[k] A) (hq : Function.Surjective q)
  (he : Equivariant σ ρ q.toLinearMap)

include hq in
theorem induced (hc : ∀ (g : J) x, q x = 0 → q (σ g x) = 0) :
    ∃ a : J →ₐ[k] Module.End k A, Equivariant σ a q.toLinearMap := by
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  have h (x : A) : q (s x) = x := LinearMap.congr_fun hs x
  let f : J →ₗ[k] Module.End k A :=
    { toFun := fun g => q.toLinearMap.comp ((σ g).comp s)
      map_add' := by intro a b; ext x; simp
      map_smul' := by intro c a; ext x; simp }
  have heq (g : J) (x : F) : q (σ g x) = f g (q x) := by
    have H := hc g (x-s (q x)) (by rw [map_sub,h,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at H
    exact H
  refine ⟨AlgHom.ofLinearMap f ?_ ?_,heq⟩
  · ext y
    obtain ⟨x,rfl⟩ := hq y
    rw [← heq,map_one,one_apply_eq_self,one_apply_eq_self]
  · intro a b
    ext y
    obtain ⟨x,rfl⟩ := hq y
    rw [mul_apply_eq_comp,← heq,← heq,← heq,map_mul,mul_apply_eq_comp]

include he in
theorem induced_unit (hu : UnitAction σ) : UnitAction ρ := by
  intro g
  have H : q (σ g 1) = ρ g (q 1) := he g 1
  rw [hu _,map_smul,map_one] at H
  exact H.symm

include he hq in
theorem induced_mul (hm : MultActionCompat σ) : MultActionCompat ρ := by
  intro g x y
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  have eq (t : J) (z : F) : q (σ t z) = ρ t (q z) := he t z
  rw [← map_mul,← eq,hm]
  simp only [map_sum,map_mul q,eq]

include he hq in
theorem induced_braided (hb : Braided σ T) : Braided ρ T := by
  intro x y
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  have eq (t : J) (z : F) : q (σ t z) = ρ t (q z) := he t z
  rw [← map_mul,hb _ _]
  simp only [map_sum,map_mul q,eq]

include he hq in
theorem induced_scalars (u : J) (hu : counit (R:=k) u = 1)
    (h : ∀ g : J, g*u = counit (R:=k) g • u)
    (hc : ScalarInvariants σ) : ScalarInvariants ρ := by
  intro x hx
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨c,hc'⟩ := hc (σ u a) (fun g => by
    rw [← mul_apply_eq_comp,← map_mul,h,map_smul]; rfl)
  have H : q (σ u a) = ρ u (q a) := he u a
  rw [hx,hu,one_smul,hc',map_smul,map_one] at H
  exact ⟨c,H.symm⟩

end Channel
end LeanK6.ColoredSpheres.Braid


