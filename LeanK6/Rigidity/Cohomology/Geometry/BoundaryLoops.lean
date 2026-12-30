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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Reduction from normal-crossing charts to twist tests. After ramification, the local
monodromies are represented by commuting twists. Conversely, each twist is detected up
to conjugacy and ramification by a chart, possibly in higher codimension.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module Constituent Crossing
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (τ : Γ →* Module.End K V) (s : Set Γ)

/-- The local groups and their coordinate axes for a possibly infinite family of charts. -/
structure Charts (Γ : Type*) [Group Γ] where
  I : Type
  dim : I → ℕ
  loops : ∀ i, Loops (dim i) →* Γ

variable (D : Charts Γ)

def Lifts : Prop := ∀ i j, DiskLift s (D.loops i (axis j))

def Detects : Prop := Cochain.Sees s D.loops

theorem finite_order {G : Type*} [Group G] (ρ : G →* Module.End K V)
    (fin : (Set.range ρ).Finite) (x : G) : IsOfFinOrder (ρ x) := by
  have h : IsOfFinOrder (ρ.toHomUnits x) := by
    by_contra hc
    have hi : Function.Injective (fun n : ℕ => ρ (x ^ n)) := by
      intro i j eq
      have he : ρ.toHomUnits x ^ i = ρ.toHomUnits x ^ j := by
        rw [← map_pow,← map_pow]
        exact Units.ext eq
      exact (pow_inj_iff_of_orderOf_eq_zero (orderOf_eq_zero_iff.mpr hc)).mp he
    exact (Set.infinite_range_of_injective hi) (fin.subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,rfl⟩))
  obtain ⟨m,hm,hp⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Units.val hp⟩

variable (fin : ∀ i, (Set.range (τ.comp (meridian s i))).Finite)
include fin

theorem torsion (g : Γ) (hg : g ∈ s) : IsOfFinOrder (τ g) := by
  have h := finite_order _ (fin ⟨g,hg⟩) (axis 0)
  simpa only [MonoidHom.comp_apply,meridian_axis] using h

theorem chart_orders (lift : Lifts s D) (i : D.I) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ j, τ (D.loops i (axis j)) ^ m = 1 := by
  apply uniform_order τ (D.loops i)
  intro j
  obtain ⟨B,m,f,h,c,u,t⟩ := lift i j
  exact ⟨B,m,f,h,c,fun g hg => torsion τ s fin g (u hg),t⟩

/-- Finiteness of the joint monodromy group. -/
theorem chart_finite (lift : Lifts s D) (i : D.I) :
    (Set.range (τ.comp (D.loops i))).Finite := by
  obtain ⟨m,hm,h⟩ := chart_orders τ s D fin lift i
  letI : NeZero m := ⟨hm⟩
  exact finite_image m _ h

variable [CharZero K]

theorem local_le (lift : Lifts s D) (sees : Detects s D) :
    Cochain.localKernel τ (axes D.dim D.loops) ≤
      Cochain.localKernel τ (axes (fun _ : s => 1) (meridian s)) := by
  rw [← only_axes τ D.dim D.loops (chart_orders τ s D fin lift)]
  intro x hx
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := Cochain.rep τ b
  change Cochain.cls p ∈ Cochain.localKernel p.T D.loops at hx
  change Cochain.cls p ∈ Cochain.localKernel p.T _
  have loc := Cochain.local_zero p D.loops s sees hx
  apply (Cochain.in_localKernel p _).mpr
  rintro ⟨t,j⟩
  have ht : (p.pull (meridian s t)).Principal := by
    obtain ⟨m,hm,ho⟩ := (torsion τ s fin t t.property).exists_pow_eq_one
    letI : NeZero m := ⟨hm.ne'⟩
    have h' : ∀ i, (p.pull (meridian s t)).T (axis i) ^ m = 1 := by
      intro i
      change τ (meridian s t (axis i)) ^ m = 1
      rw [meridian_axis]; exact ho
    apply (principal_on_axes m _ h').mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,hl,q,hq⟩ := loc t t.property
    refine ⟨l,hl,q,?_⟩
    change p.b (meridian s t (axis i ^ l)) =
      p.T (meridian s t (axis i ^ l)) q - q
    rw [map_pow,meridian_axis]; exact hq
  exact (p.pull (meridian s t)).principal_pull (zpowersHom _ (axis j)) ht

end LeanK6.PeriodMaps.Sphere.LocalSystems
