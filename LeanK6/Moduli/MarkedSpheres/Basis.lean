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

public import LeanK6.Moduli.MarkedSpheres.LocalFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve.Family
variable {Y : Type*} [TopologicalSpace Y] [NeZero r] (F : Family m r Y)
variable (hm : 2 ≤ m) {C : Tree m}

structure Basis (hm : 2 ≤ m) (C : Tree m) (y : Y) (t : Index m → ℂ) : Prop where
  mem : (F.atPoint y).base ∈ C.locus
  nonzero : ∀ k, t k ≠ 0
  roots : ∀ k, t k ^ r = F.factor hm C k y
  off : ∀ S : Cut m, S.val ∉ C.vertices → t (.inr S) * (F.atPoint y).sectionVal (.inr S) = 1

def adjust (C : Tree m) (k : Index m) (y : Y) (t : ℂ) : ℂ :=
  match k with
  | .inl _ => t
  | .inr S => if S.val ∈ C.vertices then t else ((F.atPoint y).sectionVal (.inr S))⁻¹

theorem at_unit {y : Y} (h : (F.atPoint y).base ∈ C.locus)
    {S : Cut m} (a : S.val ∉ C.vertices) {t : ℂ} (p : t ^ r = F.factor hm C (.inr S) y) :
    (F.atPoint y).sectionVal (.inr S) ≠ 0 ∧
    ((F.atPoint y).sectionVal (.inr S))⁻¹ ^ r = F.factor hm C (.inr S) y := by
  have b := F.normalize hm h p
  have e : (t * (F.atPoint y).sectionVal (.inr S)) ^ r = 1 := by
    rw [b]
    exact dite_eq_right a
  rw [mul_pow] at e
  have ne : (F.atPoint y).sectionVal (.inr S) ≠ 0 :=
    fun z => right_ne_zero_of_mul_eq_one e (by rw [z,zero_pow (NeZero.ne r)])
  exact ⟨ne,by rw [← p,inv_pow,← eq_inv_of_mul_eq_one_left e]⟩

theorem near_basis {y : Y} (h : (F.atPoint y).base ∈ C.locus) :
    ∃ t : Y → Index m → ℂ, ∀ᶠ z in 𝓝 y,
      F.Basis hm C z (t z) ∧ ∀ k, ContinuousAt (fun w => t w k) z := by
  choose v hv using F.near_power hm h
  refine ⟨fun z k => F.adjust C k z (v k z),?_⟩
  filter_upwards [eventually_all.mpr hv,
    F.base.continuousAt.preimage_mem_nhds (C.locus_open.mem_nhds h)] with z hz a
  have e (k : Index m) :
      ContinuousAt (fun w => F.adjust C k w (v k w)) z ∧
      F.adjust C k z (v k z) ≠ 0 ∧ F.adjust C k z (v k z) ^ r = F.factor hm C k z := by
    rcases k with i|S
    · exact hz _
    by_cases b : S.val ∈ C.vertices
    · simpa only [adjust,ite_eq_left b] using hz (.inr S)
    have g := F.at_unit hm a b (hz (.inr S)).2.2
    simp only [adjust,ite_eq_right b]
    exact ⟨(F.sections _).continuousAt.inv₀ g.1,inv_ne_zero g.1,g.2⟩
  refine ⟨⟨a,fun k => (e k).2.1,fun k => (e k).2.2,?_⟩,fun k => (e k).1⟩
  intro S b
  rw [adjust,ite_eq_right b]
  exact inv_mul_cancel₀ (F.at_unit hm a b (hz (.inr S)).2.2).1

end RootCurve.Family

end LeanK6.Divisibility.Moduli
end
