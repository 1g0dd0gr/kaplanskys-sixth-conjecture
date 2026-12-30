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
Localization and homology commute, including nonregular denominators.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Localize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside.Complex
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

variable {R : Type*} [CommRing R]
  {X Y : ℕ → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
  (d : ∀ i, X (i+1) →ₗ[R] X i) (b : ∀ i, Y (i+1) →ₗ[R] Y i)
  (f : ∀ i, X i →ₗ[R] Y i) (hf : ∀ i x, b i (f (i+1) x) = f i (d i x))

abbrev boundaries (n : ℕ) := (range (d (n+1))).comap (ker (d n)).subtype
abbrev H (n : ℕ) := ker (d n) ⧸ boundaries d n

def onKer (n : ℕ) : ker (d n) →ₗ[R] ker (b n) :=
  ((f (n+1)).comp (ker (d n)).subtype).codRestrict _ (by
    intro x
    rw [mem_ker,comp_apply,Submodule.subtype_apply,hf,mem_ker.mp x.property,map_zero])

def onH (n : ℕ) : H d n →ₗ[R] H b n :=
  (boundaries d n).mapQ (boundaries b n) (onKer d b f hf n) (by
    intro x hx
    change x.val ∈ range (d (n+1)) at hx
    obtain ⟨y,hy⟩ := hx
    change f (n+1) x.val ∈ range (b (n+1))
    exact ⟨f (n+2) y,(hf _ _).trans (congrArg _ hy)⟩)

abbrev cls (n : ℕ) (x : X (n+1)) (hx : d n x = 0) : H d n :=
  Submodule.Quotient.mk (⟨x,hx⟩ : ker (d n))

theorem onH_mk (n : ℕ) (x : ker (d n)) :
    onH d b f hf n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (onKer d b f hf n x) := rfl

theorem onH_onto (n : ℕ)
    (h : ∀ y, b n y = 0 → ∃ x, d n x = 0 ∧ y - f (n+1) x ∈ range (b (n+1))) :
    Function.Surjective (onH d b f hf n) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨x,hx,he⟩ := h y.val y.property
    refine ⟨cls d n x hx,?_⟩
    rw [cls,onH_mk]
    exact ((Submodule.Quotient.eq (boundaries b n)).mpr he).symm

theorem onH_inj (n : ℕ)
    (h : ∀ x, d n x = 0 → f (n+1) x ∈ range (b (n+1)) → x ∈ range (d (n+1))) :
    Function.Injective (onH d b f hf n) := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro x hx
  rw [mem_ker] at hx
  rw [Submodule.mem_bot]
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [onH_mk,Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact h x.val x.property hx

variable (S : Submonoid R) [∀ i, IsLocalizedModule S (f i)]

include f in
theorem scalar_bij (i : ℕ) (p : S) :
    Function.Bijective (fun y : Y i => (p:R) • y) :=
  (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (f i) p)

include f in
theorem class_bij (n : ℕ) (p : S) :
    Function.Bijective (fun y : H b n => (p:R) • y) := by
  constructor
  · intro y z
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        simp only [← Submodule.Quotient.mk_smul,Submodule.Quotient.eq]
        rintro ⟨w,hw⟩
        obtain ⟨x,hx⟩ := (scalar_bij f S (n+2) p).2 w
        refine ⟨x, (scalar_bij f S (n+1) p).1 ?_⟩
        change (p:R) • b (n+1) x = (p:R) • (y.val-z.val)
        rw [← map_smul,show (p:R) • x = w from hx,smul_sub]
        exact hw
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨x,hx⟩ := (scalar_bij f S (n+1) p).2 y.val
      change (p:R) • x = y.val at hx
      have hy : b n x = 0 := by
        apply (scalar_bij f S n p).1
        change (p:R) • b n x = (p:R) • (0 : Y n)
        rw [← map_smul,hx,mem_ker.mp y.property,smul_zero]
      refine ⟨cls b n x hy,?_⟩
      change (p:R) • Submodule.Quotient.mk (⟨x,hy⟩ : ker (b n)) = _
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hx)

theorem homology_localized (n : ℕ) : IsLocalizedModule S (onH d b f hf n) where
  map_units p := (Module.End.isUnit_iff _).mpr (class_bij b f S n p)
  surj y := by
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨⟨x,p⟩,hp⟩ := IsLocalizedModule.surj S (f (n+1)) y.val
      change (p:R) • y.val = f (n+1) x at hp
      have hz : f n (d n x) = 0 := by
        rw [← hf,← hp,map_smul,mem_ker.mp y.property,smul_zero]
      obtain ⟨q,hq⟩ := (IsLocalizedModule.eq_zero_iff S (f n)).mp hz
      have hx : d n ((q:R) • x) = 0 := (map_smul _ _ _).trans hq
      refine ⟨(cls d n ((q:R) • x) hx,q*p),?_⟩
      change ((q:R)*(p:R)) • Submodule.Quotient.mk y = onH d b f hf n _
      rw [← Submodule.Quotient.mk_smul,cls,onH_mk]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change ((q:R)*(p:R)) • y.val = f (n+1) ((q:R) • x)
      rw [mul_smul,hp,map_smul]
  exists_of_eq := by
    intro x y he
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [onH_mk,onH_mk,Submodule.Quotient.eq] at he
        obtain ⟨w,hw⟩ := he
        change b (n+1) w = f (n+1) x.val - f (n+1) y.val at hw
        obtain ⟨⟨z,p⟩,hp⟩ := IsLocalizedModule.surj S (f (n+2)) w
        change (p:R) • w = f (n+2) z at hp
        have he : f (n+1) (d (n+1) z) = f (n+1) ((p:R) • (x.val-y.val)) := by
          rw [← hf,← hp,map_smul,hw,map_smul,map_sub]
        obtain ⟨q,hq⟩ := (IsLocalizedModule.eq_iff_exists S (f (n+1))).mp he
        refine ⟨q*p,?_⟩
        simp only [Submonoid.smul_def,← Submodule.Quotient.mk_smul,Submodule.Quotient.eq]
        refine ⟨(q:R) • z,?_⟩
        change d (n+1) ((q:R) • z) = ((q:R)*(p:R)) • x.val - ((q:R)*(p:R)) • y.val
        rw [map_smul,← smul_sub,mul_smul]
        exact hq

end Divisibility.InvariantHomology.Outside.Complex
