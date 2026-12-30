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

public import LeanK6.ColoredSpheres.RibbonOperators.Induced

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2, Lemma 3.2 (2): the invariant obtained from the semisimple quotient

For a semisimple algebra the invariant separability element averages a
J-linear retraction to a J-linear map of right modules. We apply this to the
image of the augmentation ideal in the semisimple quotient of the unitization.
The value of the projection at the unit is an invariant, which is lifted by
the normalized integral.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.Channel
open LeanK6.PeriodMaps.InvariantIntegral

variable {k J : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Ring J] [HopfAlgebra k J]
  [IsSemisimpleRing J]

/-- A stable subspace has a J-linear retraction. -/
theorem stable_retraction {F : Type*} [AddCommGroup F] [Module k F] (ρ : J →ₐ[k] Module.End k F)
    (I : Submodule k F) (hI : ∀ h, ∀ x ∈ I, ρ h x ∈ I) :
    ∃ p : F →ₗ[k] F, (∀ x, p x ∈ I) ∧ (∀ x ∈ I, p x = x) ∧ Equivariant ρ ρ p := by
  letI : Module J F := Module.compHom F ρ.toRingHom
  have act (h : J) (x : F) : h • x = ρ h x := rfl
  let U : Submodule J F := { I.toAddSubmonoid with smul_mem' := hI }
  obtain ⟨V,hV⟩ := exists_isCompl U
  let f := U.subtype.comp (U.projectionOnto V hV)
  refine ⟨{ f with map_smul' := ?_ },fun x => (U.projectionOnto V hV x).property,?_,
    fun h x => f.map_smul h x⟩
  · intro c x
    have hc (y : F) : c • y = algebraMap k J c • y := by
      rw [act,AlgHom.commutes]; rfl
    change f (c • x) = c • f x
    rw [hc,hc,map_smul]
  · intro x hx
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hV ⟨x,hx⟩)

/-- Averaging over the invariant separability element: a stable right ideal of
a semisimple algebra is the image of a J-linear right-module projection. -/
theorem right_projection {F : Type*} [Ring F] [Algebra k F] [IsSemisimpleRing F]
    [Module.Finite k F] (ρ : J →ₐ[k] Module.End k F) (hm : MultActionCompat ρ)
    (hs : Function.Involutive (antipode k (A := J)))
    (I : Submodule k F) (hI : ∀ h, ∀ x ∈ I, ρ h x ∈ I) (hr : ∀ x ∈ I, ∀ y, x*y ∈ I) :
    ∃ p : F →ₗ[k] F, (∀ x, p x ∈ I) ∧ (∀ x ∈ I, p x = x) ∧
      (∀ x y, p (x*y) = p x * y) ∧ Equivariant ρ ρ p := by
  obtain ⟨f,hf,hf',he⟩ := stable_retraction ρ I hI
  obtain ⟨s,hs'⟩ := equivariant_split_of_finite ρ hm hs
  let μ : F ⊗[k] F →ₗ[k] F := (LinearMap.mul' k F).comp (f.rTensor F)
  have hμ (a b : F) : μ (a ⊗ₜ[k] b) = f a * b := rfl
  refine ⟨μ.comp s.sec,fun x => ?_,fun x hx => ?_,fun x y => ?_,fun h x => ?_⟩
  · change μ (s.sec x) ∈ I
    induction s.sec x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact I.add_mem ha hb
    | tmul a b => exact hr _ (hf a) b
  · have H : μ.comp (TensorProduct.map (LinearMap.mulLeft k x) LinearMap.id) =
        (LinearMap.mulLeft k x).comp (LinearMap.mul' k F) := by
      apply TensorProduct.ext'
      intro a b
      change f (x*a) * b = x * (a*b)
      rw [hf' _ (hr x hx a),mul_assoc]
    have h := LinearMap.congr_fun H (s.sec 1)
    change μ (s.sec x) = x
    conv_lhs => rw [← mul_one x]
    rw [s.left]
    refine h.trans ?_
    change x * LinearMap.mul' k F (s.sec 1) = x
    rw [s.splits,mul_one]
  · have H : μ.comp (TensorProduct.map LinearMap.id (LinearMap.mulRight k y)) =
        (LinearMap.mulRight k y).comp μ := by
      apply TensorProduct.ext'
      intro a b
      exact (mul_assoc (f a) b y).symm
    change μ (s.sec (x*y)) = μ (s.sec x) * y
    rw [s.right]
    exact LinearMap.congr_fun H (s.sec x)
  · change μ (s.sec (ρ h x)) = ρ h (μ (s.sec x))
    rw [hs',map_sum]
    induction s.sec x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,Finset.sum_add_distrib,ha,hb]
    | tmul a b =>
      rw [hμ,hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.map_tmul,hμ,he]

variable {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

/-- Since the radical is nilpotent and the product is surjective, the image
of A in the semisimple quotient of its unitization is nonzero. -/
theorem image_ne_zero (k : Type*) [Field k] {A : Type*}
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [Module.Finite k (Unitization k A)] [Nontrivial A]
    (hm : Function.Surjective (LinearMap.mul' k A)) :
    ∃ x : A, (x : Unitization k A) ∉ Ring.jacobson (Unitization k A) := by
  haveI : IsArtinianRing (Unitization k A) := IsArtinianRing.of_finite k _
  let I := Ring.jacobson (Unitization k A)
  by_contra! hI
  have hp (n : ℕ) (x : A) : (x : Unitization k A) ∈ I^n := by
    induction n generalizing x with
    | zero => rw [Submodule.pow_zero,Ideal.one_eq_top]; trivial
    | succ n ih =>
      rw [Submodule.pow_succ]
      obtain ⟨z,rfl⟩ := hm x
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        rw [LinearMap.mul'_apply,Unitization.inr_mul]
        exact Ideal.mul_mem_mul (ih a) (hI b)
      | add a b ha hb =>
        rw [map_add,Unitization.inr_add]
        exact Ideal.add_mem _ ha hb
  obtain ⟨n,hn⟩ : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  obtain ⟨x,hx⟩ := exists_ne (0:A)
  have h := hp n x
  rw [hn] at h
  change (x : Unitization k A) = 0 at h
  exact hx (Unitization.inr_injective (R := k) (h.trans (Unitization.inr_zero k).symm))

/-- Existence of a nonzero invariant in a finite-dimensional nonunital
algebra with surjective product (Lemma 3.2 (2)). -/
theorem invariant_of_surjective_mul [Module.Finite k A] [Nontrivial A]
    (ρ : J →ₐ[k] Module.End k A) (hs : Function.Involutive (antipode k (A := J)))
    (hm : ∀ (h : J) (x y : A), ρ h (x * y) =
      ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) x * ρ ((ℛ k h).right i) y)
    (hp : Function.Surjective (LinearMap.mul' k A)) :
    ∃ y : A, y ≠ 0 ∧ ∀ h : J, ρ h y = counit (R := k) h • y := by
  haveI : Module.Finite k (Unitization k A) :=
    Module.Finite.of_surjective (Unitization.linearEquiv k k A).symm.toLinearMap
      (Unitization.linearEquiv k k A).symm.surjective
  let N := Ring.jacobson (Unitization k A)
  let q := Ideal.Quotient.mkₐ k N
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  have h0 (x : Unitization k A) : q x = 0 ↔ x ∈ N := Ideal.Quotient.eq_zero_iff_mem
  haveI : Module.Finite k (Unitization k A ⧸ N) := Module.Finite.of_surjective q.toLinearMap hq
  haveI : IsArtinianRing (Unitization k A) := IsArtinianRing.of_finite k _
  haveI : IsSemisimpleRing (Unitization k A ⧸ N) := IsSemiprimaryRing.isSemisimpleRing
  have hc := onUnit_compat ρ hm
  obtain ⟨σ,H⟩ := induced (onUnit ρ) q hq fun g x hx =>
    (h0 _).mpr (jacobson_stable (onUnit ρ) hc hs g ((h0 x).mp hx))
  have eq (g : J) (x : A) : σ g (q x) = q (ρ g x : A) := by
    rw [← onUnit_inr]
    exact (H g _).symm
  -- the augmentation ideal of the semisimple quotient
  let I : Submodule k (Unitization k A ⧸ N) :=
    LinearMap.range (q.toLinearMap.comp (Unitization.inrHom k k A))
  have mem (x : A) : q (x : Unitization k A) ∈ I := ⟨x,rfl⟩
  obtain ⟨p,hpI,hpid,hpr,hpe⟩ := right_projection σ (induced_mul σ (onUnit ρ) q hq H hc) hs I
    (by rintro h _ ⟨x,rfl⟩; exact (eq h x) ▸ mem _)
    (by
      rintro _ ⟨x,rfl⟩ y
      obtain ⟨y,rfl⟩ := hq y
      have h : (x : Unitization k A) * y = (((x : Unitization k A) * y).snd : A) :=
        Unitization.ext (by simp) rfl
      change q (x : Unitization k A) * q y ∈ I
      rw [← map_mul,h]
      exact mem _)
  -- the value of the projection at the unit
  obtain ⟨a,ha⟩ := hpI 1
  replace ha : q (a : Unitization k A) = p 1 := ha
  have hinv (h : J) : σ h (p 1) = counit (R := k) h • p 1 := by
    have h1 : σ h 1 = counit (R := k) h • 1 := by
      have h := H h 1
      change q (onUnit ρ _ 1) = σ _ (q 1) at h
      rw [onUnit_one,map_smul,map_one] at h
      exact h.symm
    rw [← hpe,h1,map_smul]
  have hne : p 1 ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := image_ne_zero k hp
    apply hx
    rw [← h0,← hpid _ (mem x),← one_mul (q (x : Unitization k A)),hpr,h,zero_mul]
  -- exactness of invariants
  obtain ⟨e,he,hi⟩ := normalized_integral k J
  refine ⟨ρ e a,fun hz => hne ?_,fun h => ?_⟩
  · have h := eq e a
    rw [ha,hinv,he,one_smul,hz,Unitization.inr_zero,map_zero] at h
    exact h
  · rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl

end LeanK6.ColoredSpheres.Braid.Channel
