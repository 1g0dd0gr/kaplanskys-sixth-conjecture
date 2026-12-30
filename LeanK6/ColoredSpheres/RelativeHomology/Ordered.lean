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

public import LeanK6.ColoredSpheres.RelativeHomology.Meridians

@[expose] public section

/-! Ordered and colored versions of the same twist-power quotient, with
an exact kernel computation and reduction of joint detection for H¹.
For a conjugation-stable peripheral family there is no loss of relations
on passing to the subgroup. -/

noncomputable section
namespace LeanK6.PeriodMaps.OrderedPowers

variable {Γ : Type*} [Group Γ]

abbrev colored (s : Set Γ) (r : ℕ) : Subgroup Γ :=
  Subgroup.normalClosure ((fun t => t ^ r) '' s)

abbrev ordered (H : Subgroup Γ) (s : Set Γ) (r : ℕ) : Subgroup H :=
  colored (H.subtype ⁻¹' s) r

variable (H : Subgroup Γ) (s : Set Γ) (r : ℕ)

theorem relation {t : Γ} (ht : t ∈ s) : t ^ r ∈ colored s r :=
  Subgroup.subset_normalClosure ⟨t,ht,rfl⟩

theorem le_comap : ordered H s r ≤ (colored s r).comap H.subtype := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,hx,rfl⟩
  change H.subtype (x^r) ∈ colored s r
  rw [map_pow]
  exact relation s r hx

theorem exact_map (sub : s ⊆ H) (stable : ∀ g t, t ∈ s → g * t * g⁻¹ ∈ s) :
    (ordered H s r).map H.subtype = colored s r := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (le_comap H s r)) ?_
  change Subgroup.closure (Group.conjugatesOfSet ((fun t => t ^ r) '' s)) ≤ _
  rw [Subgroup.closure_le]
  intro t ht
  obtain ⟨_,⟨x,hx,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ht
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  let y : H := ⟨g*x*g⁻¹,sub (stable g x hx)⟩
  refine ⟨y^r,relation (H.subtype ⁻¹' s) r (show y ∈ H.subtype ⁻¹' s from stable g x hx),?_⟩
  rw [map_pow]
  exact (map_pow (MulAut.conj g) x r).symm

theorem exact_comap (sub : s ⊆ H) (stable : ∀ g t, t ∈ s → g * t * g⁻¹ ∈ s) :
    (colored s r).comap H.subtype = ordered H s r := by
  rw [← exact_map H s r sub stable]
  exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _

def incl : (H ⧸ ordered H s r) →* (Γ ⧸ colored s r) :=
  QuotientGroup.map _ _ H.subtype (le_comap H s r)

theorem incl_mk (x : H) :
    incl H s r (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (H.subtype x) := rfl

theorem incl_inj (sub : s ⊆ H) (stable : ∀ g t, t ∈ s → g * t * g⁻¹ ∈ s) :
    Function.Injective (incl H s r) := by
  intro x y he
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [incl_mk,incl_mk] at he
  rw [← div_eq_one, ← map_div, ← map_div] at he
  rw [← div_eq_one, ← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← exact_comap H s r sub stable]
  exact (QuotientGroup.eq_one_iff (N := colored s r) (H.subtype (x/y))).mp he

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [Finite (Γ ⧸ H)]

theorem principal (p : Period K (Γ ⧸ colored s r) E)
    (hp : (p.pull (incl H s r)).Principal) : p.Principal := by
  apply Period.principal_of_surjective p (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  exact (p.pull (QuotientGroup.mk' _)).finite_index H
    ((p.pull (incl H s r)).principal_pull (QuotientGroup.mk' _) hp)

omit [CharZero K] in
theorem joint_period {A I : Type*} [Group A] {J : I → Type*} [∀ i, Group (J i)]
    (f : ∀ i, J i →* A) (q : Period K A E) (joint : Cochain.localKernel q.T f = ⊥)
    (h : ∀ i, (q.pull (f i)).Principal) : q.Principal := by
  apply (Cochain.class_zero q).mp
  have h' := (Cochain.in_localKernel q f).mpr h
  rwa [joint,Submodule.mem_bot] at h'

theorem detect {I : Type*} {J : I → Type*} [∀ i, Group (J i)]
    (f : ∀ i, J i →* (H ⧸ ordered H s r))
    (ρ : (Γ ⧸ colored s r) →* Module.End K E)
    (joint : Cochain.localKernel (ρ.comp (incl H s r)) f = ⊥)
    (each : ∀ p : Period K (Γ ⧸ colored s r) E, p.T = ρ →
        ∀ i, ((p.pull (incl H s r)).pull (f i)).Principal) :
    Rigid ρ := by
  intro p hp
  subst ρ
  exact principal H s r p (joint_period f (p.pull (incl H s r)) joint (each p rfl))

end LeanK6.PeriodMaps.OrderedPowers
