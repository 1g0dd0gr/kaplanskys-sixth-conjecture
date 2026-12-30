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

public import LeanK6.SphereIntegrality.Arithmetic.WeightZero

@[expose] public section

/-! # Intertwiners over the geometric subgroup

An abelian arithmetic quotient acts by conjugation on the geometric
intertwiners. In any nonzero invariant subspace it has a common
eigenvector. Between two irreducible arithmetic systems this vector
is an invertible intertwiner up to an unramified character.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
open Module Constituent Constituent.Extension
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 150000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (R T : G →* End ℂ V) (H : Subgroup G)

def action : G →* End ℂ (End ℂ V) where
  toFun g :=
    { toFun := fun A => R g * A * T g⁻¹
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro A
    change R 1 * A * T (1:G)⁻¹ = A
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    change R (g*h) * A * T (g*h)⁻¹ = R g * (R h * A * T h⁻¹) * T g⁻¹
    simp only [mul_inv_rev,map_mul,mul_assoc]

abbrev space := HZero (T.comp H.subtype) (R.comp H.subtype)

theorem geometric_iff (A : End ℂ V) :
    A ∈ space R T H ↔ ∀ g ∈ H, action R T g A = A := by
  constructor
  · intro mem g hg
    have e : A * T g = R g * A := LinearMap.ext (mem ⟨g,hg⟩)
    change R g * A * T g⁻¹ = A
    rw [← e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  intro h g x
  have e : R g * A * T (g.val⁻¹) = A := h _ g.property
  have a : R g * A = A * T g := by
    calc
      _ = (R g * A * T g.val⁻¹) * T g := by
        rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
      _ = _ := by rw [e]
  exact LinearMap.congr_fun a.symm x

variable [H.Normal]

theorem space_stable : Stable (action R T) (space R T H) := by
  intro x A hA
  rw [geometric_iff] at hA ⊢
  intro g hg
  have h := hA (x⁻¹*g*x) (by simpa using
    (inferInstance : H.Normal).conj_mem g hg x⁻¹)
  rw [← mul_apply_eq_comp,← map_mul,
    show g*x = x*(x⁻¹*g*x) by simp [mul_assoc], map_mul,mul_apply_eq_comp,h]

theorem traceless_stable :
    Stable (action R R) (space R R H ⊓ LinearMap.ker (LinearMap.trace ℂ V)) := by
  intro g A h
  refine ⟨space_stable R R H _ _ h.1, ?_⟩
  change LinearMap.trace ℂ V (R g * A * R g⁻¹) = 0
  rw [LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  exact h.2

variable [FiniteDimensional ℂ V] [Nontrivial V]
    (abelian : ∀ x y : G, (y*x)⁻¹*(x*y) ∈ H)

include abelian in
theorem eigen (U : Submodule ℂ (End ℂ V))
    (invariant : Stable (action R T) U) (inside : U ≤ space R T H) (ne : U ≠ ⊥) :
    ∃ A ∈ U, A ≠ 0 ∧ ∀ g, ∃ c : ℂ, action R T g A = c • A := by
  obtain ⟨w,le⟩ := contains_simple (ρ:=action R T) ne invariant
  obtain ⟨A,hA,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne
  refine ⟨A,le hA,h0,?_⟩
  intro g
  have comm (h) (z : w.W) : w.act g (w.act h z) = w.act h (w.act g z) := by
    apply Subtype.ext
    change action R T g (action R T h z.val) = action R T h (action R T g z.val)
    have fixed := (geometric_iff R T H z.val).mp (inside (le z.property)) _ (abelian g h)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
    exact (congrArg (fun q => action R T q z.val)
      (mul_inv_cancel_left (h*g) (g*h)).symm).trans (by rw [map_mul,mul_apply_eq_comp,fixed])
  obtain ⟨a,ha⟩ := schur_scalar (Constituent.Extension.Simple.act_irred w) (w.act g) comm
  exact ⟨a,congrArg Subtype.val (LinearMap.congr_fun ha (⟨A,hA⟩ : w.W))⟩

theorem bijective (irr : Irreducible R) (A : End ℂ V) (ne : A ≠ 0)
    (a : ∀ g, ∃ c : ℂ, action R T g A = c • A) : Function.Bijective A := by
  have stable : Stable R (LinearMap.range A) := by
    rintro g _ ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := a g
    have t : R g * A = c • (A * T g) := by
      have h : R g * A * T g⁻¹ = c • A := hc
      simpa only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,smul_mul_assoc] using
        congrArg (fun u => u * T g) h
    refine ⟨c • T g x,?_⟩
    rw [map_smul]
    exact LinearMap.congr_fun t.symm x
  have surj := LinearMap.range_eq_top.mp (irr _ stable (mt LinearMap.range_eq_bot.mp ne))
  exact ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
end
