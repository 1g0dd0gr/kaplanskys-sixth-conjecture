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
Connected étale algebras in the representation category.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Augment
public import LeanK6.ColoredSpheres.RibbonOperators.Recover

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


/-- Hypotheses of Lemma 3.4 on the semisimple quotient. -/
structure ConnectedEtale {A : Type*} [Ring A] [Algebra k A]
    (ρ : J →ₐ[k] Module.End k A) (T : Crossing k J) : Prop where
  mult : MultActionCompat ρ
  unit : Channel.UnitAction ρ
  braided : Channel.Braided ρ T
  connected : ScalarInvariants ρ
  etale : ∃ s : SplitMul k A, ∀ (x : A) (h : J), s.sec (ρ h x) =
    ∑ j ∈ (ℛ k h).index, TensorProduct.map (ρ ((ℛ k h).left j))
      (ρ ((ℛ k h).right j)) (s.sec x)

namespace ConnectedEtale
variable {A : Type*} [Ring A] [Algebra k A] [Module.Finite k A]
  {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}

/-- A splitting of multiplication implies ordinary semisimplicity.
Average a projection onto the radical to get a right A-linear projection. -/
theorem semisimple_of_split (s : SplitMul k A) : IsSemisimpleRing A := by
  let N := Ring.jacobson A
  let I := N.restrictScalars k
  obtain ⟨V,hV⟩ := exists_isCompl I
  let p := I.subtype.comp (I.projectionOnto V hV)
  have hp (x : A) : p x ∈ N := (I.projectionOnto V hV x).property
  have hid (x : A) (hx : x ∈ N) : p x = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hV ⟨x,hx⟩)
  let μ := (LinearMap.mul' k A).comp (p.rTensor A)
  have hm (a b : A) : μ (a ⊗ₜ[k] b) = p a * b := rfl
  have hi : μ (s.sec 1) ∈ N := by
    induction s.sec 1 using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact N.add_mem hx hy
    | tmul x y => rw [hm]; exact Ideal.mul_mem_right _ _ (hp _)
  have hn : N ≤ N*N := by
    intro x hx
    have l (z : A ⊗[k] A) : μ (TensorProduct.map (LinearMap.mulLeft k x) LinearMap.id z)
        = x * LinearMap.mul' k A z := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,ha,hb,mul_add]
      | tmul a b =>
        rw [TensorProduct.map_tmul,LinearMap.mulLeft_apply,LinearMap.id_apply,hm,
          hid _ (Ideal.mul_mem_right a N hx),LinearMap.mul'_apply,mul_assoc]
    have r (z : A ⊗[k] A) : μ (TensorProduct.map LinearMap.id (LinearMap.mulRight k x) z)
        = μ z * x := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,ha,hb,add_mul]
      | tmul a b => rw [TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mulRight_apply,
          hm,hm,mul_assoc]
    have he : μ (s.sec 1) * x = x := by
      rw [← r,← s.right,one_mul,← mul_one x,s.left,l,s.splits,mul_one]
    exact he ▸ Ideal.mul_mem_mul hi hx
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n,h₀⟩ : IsNilpotent N := IsSemiprimaryRing.isNilpotent
  have h (i : ℕ) : N ≤ N^i := by
    induction i with
    | zero => rw [Submodule.pow_zero,Ideal.one_eq_top]; exact le_top
    | succ i ih => rw [Submodule.pow_succ]; exact hn.trans (Ideal.mul_mono ih le_rfl)
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (eq_bot_iff.mpr ((h n).trans_eq h₀))

theorem of_semisimple [CharZero k] [IsAlgClosed k] [IsSemisimpleRing A]
    (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ) (hb : Channel.Braided ρ T)
    (hc : ScalarInvariants ρ) (hs : Function.Involutive (antipode k (A:=J))) :
    ConnectedEtale ρ T :=
  ⟨hm,hu,hb,hc,MatrixBlocks.split ρ hm hs⟩

theorem trace_basis [CharZero k] [IsAlgClosed k] (H : ConnectedEtale ρ T)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι k A) :
    ∃ d : ι → A, ∀ i x, reg k A (d i*x) = e.repr x i := by
  obtain ⟨s,_⟩ := H.etale
  have : IsSemisimpleRing A := semisimple_of_split s
  exact dual_exists e (isUnit_iff_ne_zero.mpr (semisimple_gram_ne_zero k e))

end ConnectedEtale

end Divisibility.InvariantHomology
