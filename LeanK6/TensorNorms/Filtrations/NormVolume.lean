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

public import LeanK6.TensorNorms.FusionCategories.DetLine

@[expose] public section

/-!
# Intrinsic determinant differences on normed spaces

The absolute value depends on a reference basis. The difference between
the determinant values of two norms on the same space is independent
of this choice and is used across exact sequences.
-/

noncomputable section
namespace LeanK6.Flag

open Module LeanK6.Orthogonal
open scoped TensorProduct

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)}
variable {s t : V → WithTop ℝ} {q r : W → WithTop ℝ}

variable [FiniteDimensional K V]

variable (B : ScalarBalls w) (hw : Function.Surjective w)
include B hw

theorem volume_mono (hs : IsNorm w s) (ht : IsNorm w t) (h : ∀ x, t x ≤ s x) :
    volume w t ≤ volume w s := by
  obtain ⟨a,ha⟩ := hs.basis B hw
  obtain ⟨b,hb⟩ := ht.basis B hw
  rw [← sub_nonneg, volume_diff ha hb]
  exact onb_order ha hb h

theorem volume_shift (hs : IsNorm w s) (ht : IsNorm w t)
    (d : ℝ) (h : ∀ x, (d : WithTop ℝ) + t x ≤ s x) :
    (finrank K V : ℝ) * d ≤ volume w s - volume w t := by
  obtain ⟨a,ha⟩ := hs.basis B hw
  obtain ⟨b,hb⟩ := ht.basis B hw
  have e := DetLine.shift B hw hs ht (DetLine.wedge_ne (finBasis K V)) d h
  rwa [DetLine.value, DetLine.value, DetLine.reference ha, DetLine.reference hb,
    WithTop.untopD_coe, WithTop.untopD_coe] at e

/- Determinant normalization under arbitrary linear changes of variables.
Each side uses its own reference vector. -/
variable [FiniteDimensional K W]

omit B hw [FiniteDimensional K V] [FiniteDimensional K W] in
theorem onb_map {a : Basis ι K V} (ha : IsONB w s a) (e : V ≃ₗ[K] W)
    (h : ∀ x, q (e x) = s x) : IsONB w q (a.map e) := by
  intro y d
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [h,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact ha x d

theorem volume_equiv (hs : IsNorm w s) (ht : IsNorm w t) (e : V ≃ₗ[K] W)
    (h : ∀ x, q (e x) = s x) (h' : ∀ x, r (e x) = t x) :
    volume w q - volume w r = volume w s - volume w t := by
  obtain ⟨a,ha⟩ := hs.basis B hw
  obtain ⟨b,hb⟩ := ht.basis B hw
  rw [volume_diff (onb_map ha e h) (onb_map hb e h'),volume_diff ha hb]
  unfold detChange
  simp [Basis.det_map,Function.comp_def]

/-- Additivity of the difference of two determinant norms under the
same short exact sequence with separately induced norms. -/
theorem volume_exact (hs : IsNorm w s) (ht : IsNorm w t)
    (hq : IsNorm w q) (hr : IsNorm w r) {p : V →ₗ[K] W}
    (hsq : IsQuotient p s q) (htr : IsQuotient p t r) :
    volume w s - volume w t =
      (volume w (fun x : LinearMap.ker p => s x) -
       volume w (fun x : LinearMap.ker p => t x)) + (volume w q - volume w r) := by
  have hx := DetLine.wedge_ne (finBasis K (LinearMap.ker p))
  have hy := DetLine.wedge_ne (finBasis K W)
  have hz := DetLine.glue_ne hsq.surjective hx hy
  rw [← DetLine.value_difference B hw hs ht hz,
    ← DetLine.value_difference B hw (hs.restrict _) (ht.restrict _) hx,
    ← DetLine.value_difference B hw hq hr hy]
  unfold DetLine.value
  rw [DetLine.exact_value B hw hs hq hsq hx hy, DetLine.exact_value B hw ht hr htr hx hy,
    add_sub_add_comm]

omit B hw [FiniteDimensional K V] [FiniteDimensional K W] in
theorem quotient_mono {p : V →ₗ[K] W} (hsq : IsQuotient p s q) (htr : IsQuotient p t r)
    (h : ∀ x, t x ≤ s x) (y : W) : r y ≤ q y := by
  obtain ⟨x,hx,hv⟩ := (htr y).2
  exact hv.symm.le.trans ((h x).trans ((hsq y).1 x hx))

theorem volume_push (hs : IsNorm w s) (ht : IsNorm w t)
    (hq : IsNorm w q) (hr : IsNorm w r) {p : V →ₗ[K] W}
    (hsq : IsQuotient p s q) (htr : IsQuotient p t r)
    (h : ∀ x, t x ≤ s x) :
    volume w q - volume w r ≤ volume w s - volume w t := by
  rw [volume_exact B hw hs ht hq hr hsq htr]
  exact le_add_of_nonneg_left (sub_nonneg.mpr
    (volume_mono B hw (hs.restrict _) (ht.restrict _) (fun x => h x)))

theorem volume_kernel (hs : IsNorm w s) (ht : IsNorm w t)
    (hq : IsNorm w q) (hr : IsNorm w r) {p : V →ₗ[K] W}
    (hsq : IsQuotient p s q) (htr : IsQuotient p t r)
    (h : ∀ x, t x ≤ s x) :
    volume w (fun x : LinearMap.ker p => s x) -
      volume w (fun x : LinearMap.ker p => t x) ≤ volume w s - volume w t := by
  rw [volume_exact B hw hs ht hq hr hsq htr]
  exact le_add_of_nonneg_right (sub_nonneg.mpr
    (volume_mono B hw hq hr (quotient_mono hsq htr h)))


/-- Restriction along an injection does not increase the loss of two
comparable norms. -/
theorem volume_pull (hs : IsNorm w s) (ht : IsNorm w t)
    (h : ∀ x, t x ≤ s x) (i : W →ₗ[K] V) (hi : Function.Injective i) :
    volume w (s ∘ i) - volume w (t ∘ i) ≤ volume w s - volume w t := by
  let P := LinearMap.range i
  obtain ⟨q,hq,hsq⟩ := hs.quotient B hw P.mkQ P.mkQ_surjective
  obtain ⟨r,hr,htr⟩ := ht.quotient B hw P.mkQ P.mkQ_surjective
  have he := volume_kernel B hw hs ht hq hr hsq htr h
  let e := (LinearEquiv.ofInjective i hi).trans
    (LinearEquiv.ofEq P (LinearMap.ker P.mkQ) P.ker_mkQ.symm)
  rw [← volume_equiv B hw (hs.pullback i hi) (ht.pullback i hi) e
    (q := fun x : LinearMap.ker P.mkQ => s x) (r := fun x : LinearMap.ker P.mkQ => t x)
    (fun _ => rfl) (fun _ => rfl)]
  exact he

variable {Z : Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

theorem volume_exact_of_injection (hs : IsNorm w s) (ht : IsNorm w t)
    (hq : IsNorm w q) (hr : IsNorm w r) {p : V →ₗ[K] W}
    (hsq : IsQuotient p s q) (htr : IsQuotient p t r)
    (i : Z →ₗ[K] V) (hi : Function.Injective i) (he : LinearMap.range i = LinearMap.ker p) :
    volume w s - volume w t =
      (volume w (s ∘ i) - volume w (t ∘ i)) + (volume w q - volume w r) := by
  let e := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he)
  rw [volume_exact B hw hs ht hq hr hsq htr]
  rw [← volume_equiv B hw (hs.pullback i hi) (ht.pullback i hi) e
    (q := fun x : LinearMap.ker p => s x) (r := fun x : LinearMap.ker p => t x)
    (fun _ => rfl) (fun _ => rfl)]

/-- A determinant gain is at least the total gain measured on one
orthonormal basis for the initial norm. -/
theorem volume_test [Fintype ι] [DecidableEq ι] {a : Basis ι K V}
    (hs : IsNorm w s) (ha : IsONB w t a) (r : ι → ℝ)
    (h : ∀ j, (r j : WithTop ℝ) ≤ s (a j)) :
    (∑ j, r j) ≤ volume w s - volume w t := by
  obtain ⟨b,hb⟩ := hs.basis B hw
  let e := b.indexEquiv a
  rw [volume_diff (onb_reindex hb e) ha]
  exact onb_test (onb_reindex hb e) a r h

end LeanK6.Flag
