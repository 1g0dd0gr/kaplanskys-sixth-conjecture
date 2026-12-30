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

public import LeanK6.Rigidity.Cohomology.Flabby
public import LeanK6.Rigidity.Cohomology.Complex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Calculating cohomology on an open set with a flabby resolution.
The degree shift is the connecting morphism of the Ext sequence
with source the free abelian sheaf on that open set.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X : Type u} [TopologicalSpace X]
variable {S : ShortComplex (Sh X)} (h : S.ShortExact) (fl : Flabby S.X₂) (U : Opens X)

include h fl in
theorem acyclic_zero_iff :
    AcyclicOn S.X₁ U 0 ↔ Function.Surjective (S.g.hom.app (op U)) := by
  constructor
  · intro a t
    let f := (openEquiv U S.X₃).symm t
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ (FreeOpen U) h (Ext.mk₀ f)
      (zero_add 1) (a _)
    have e : Ext.homEquiv₀ z ≫ S.g = f := by
      apply (Ext.mk₀_bijective _ _).injective
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
      exact hz
    refine ⟨openEquiv U S.X₂ (Ext.homEquiv₀ z), ?_⟩
    rw [← openEquiv_natural, e]
    exact Equiv.apply_symm_apply _ _
  · intro a e
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ (FreeOpen U) h e
      (flabby_acyclic _ fl U 0 _) (zero_add 1)
    obtain ⟨s, hs⟩ := a (openEquiv U _ (Ext.homEquiv₀ x))
    have he : (openEquiv U S.X₂).symm s ≫ S.g = Ext.homEquiv₀ x := by
      apply (openEquiv U _).injective
      rw [openEquiv_natural, Equiv.apply_symm_apply]
      exact hs
    rw [← Ext.mk₀_homEquiv₀_apply x, ← he, ← Ext.mk₀_comp_mk₀_assoc,
      h.comp_extClass, Ext.comp_zero]

include h fl in
theorem acyclic_succ_iff (n : ℕ) :
    AcyclicOn S.X₁ U (n + 1) ↔ AcyclicOn S.X₃ U n := by
  constructor
  · intro a x
    obtain ⟨t, rfl⟩ := Ext.covariant_sequence_exact₃ (FreeOpen U) h x rfl (a _)
    rw [flabby_acyclic _ fl U n t, Ext.zero_comp]
  · intro a x
    obtain ⟨t, rfl⟩ := Ext.covariant_sequence_exact₁ (FreeOpen U) h x
      (flabby_acyclic _ fl U (n + 1) _) (rfl : n + 1 + 1 = _)
    rw [a t, Ext.zero_comp]

/-- A resolution expressed as the short exact sequences of successive
cocycles. This form makes restriction to open sets termwise. -/
structure FlabbySteps (X : Type u) [TopologicalSpace X] where
  Z : ℕ → Sh X
  B : ℕ → Sh X
  i : ∀ n, Z n ⟶ B n
  p : ∀ n, B n ⟶ Z (n+1)
  zero : ∀ n, i n ≫ p n = 0
  short : ∀ n, (ShortComplex.mk (i n) (p n) (zero n)).ShortExact
  flabby : ∀ n, Flabby (B n)

namespace FlabbySteps

variable (R : FlabbySteps X)

def d (n : ℕ) : R.B n ⟶ R.B (n+1) := R.p n ≫ R.i (n+1)

theorem acyclic_iff_at (k n : ℕ) :
    AcyclicOn (R.Z k) U n ↔ Function.Surjective ((R.p (k + n)).hom.app (op U)) := by
  induction n generalizing k with
  | zero => exact acyclic_zero_iff (R.short k) (R.flabby k) U
  | succ n ih =>
    rw [acyclic_succ_iff (R.short k) (R.flabby k) U]
    have hi := ih (k + 1)
    rw [show k + 1 + n = k + n.succ by omega] at hi
    exact hi

theorem acyclic_iff (n : ℕ) :
    AcyclicOn (R.Z 0) U n ↔ Function.Surjective ((R.p n).hom.app (op U)) := by
  have h := R.acyclic_iff_at U 0 n
  rw [Nat.zero_add] at h
  exact h

theorem injective_i (n : ℕ) : Function.Injective ((R.i n).hom.app (op U)) := by
  have : Mono (R.i n) := (R.short n).mono_f
  exact mono_sections _ _

theorem acyclic_iff_diff (n : ℕ) :
    AcyclicOn (R.Z 0) U n ↔ ∀ t : Sec (R.B (n+1)) U, (R.d (n+1)).hom.app (op U) t = 0 →
      ∃ s : Sec (R.B n) U, (R.d n).hom.app (op U) s = t := by
  rw [R.acyclic_iff]
  constructor
  · intro hs t ht
    have hz : (R.p (n+1)).hom.app (op U) t = 0 := by
      apply R.injective_i U (n+1+1)
      rw [map_zero]
      exact ht
    obtain ⟨v, hv⟩ := exact_sections (R.short (n+1)) U t hz
    obtain ⟨s, hs⟩ := hs v
    refine ⟨s, ?_⟩
    change (R.i (n+1)).hom.app (op U) ((R.p n).hom.app (op U) s) = t
    rw [hs]
    exact hv
  · intro h v
    have hz : (R.p (n+1)).hom.app (op U) ((R.i (n+1)).hom.app (op U) v) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op U)) (R.zero (n+1))) v
    have ht : (R.d (n+1)).hom.app (op U) ((R.i (n+1)).hom.app (op U) v) = 0 := by
      change (R.i (n+1+1)).hom.app (op U) ((R.p (n+1)).hom.app (op U) _) = 0
      rw [hz, map_zero]
    obtain ⟨s, hs⟩ := h _ ht
    exact ⟨s, R.injective_i U (n+1) hs⟩

end FlabbySteps

end LeanK6.PeriodMaps.Sphere.Geo.Derived
