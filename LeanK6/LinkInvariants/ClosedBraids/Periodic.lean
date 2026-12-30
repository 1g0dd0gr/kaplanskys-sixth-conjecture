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
public import LeanK6.LinkInvariants.ClosedBraids.Tube
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Topology Set
open scoped unitInterval

variable {g : Perm m}

def phase (t : ℝ) : I := ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

def unroll (b : Travel g) (i : Fin m) (t : ℝ) : ℂ :=
  (b (phase t)).val ((g ^ ⌊t⌋) i)

theorem unroll_add (b : Travel g) (i : Fin m) (t : ℝ) (k : ℤ) :
    unroll b i (t + k) = unroll b ((g ^ k) i) t := by
  have e : phase (t + k) = phase t := Subtype.ext (Int.fract_add_intCast _ _)
  rw [unroll, e, Int.floor_add_intCast, zpow_add, Equiv.Perm.mul_apply, unroll]

theorem unroll_unit (b : Travel g) (i : Fin m) (t : I) :
    unroll b i t.val = (b t).val i := by
  rcases t.property.2.eq_or_lt with he | hl
  · have et : t = 1 := Subtype.ext he
    have hp : phase 1 = 0 := Subtype.ext (by simp [phase])
    rw [et, unroll, show (1 : I).val = (1 : ℝ) by rfl, hp, b.source,
      Int.floor_one, zpow_one, b.target]
    rfl
  · have hp : phase t.val = t := Subtype.ext (Int.fract_eq_self.mpr ⟨t.property.1, hl⟩)
    rw [unroll, hp, Int.floor_eq_zero_iff.mpr ⟨t.property.1, hl⟩, zpow_zero]
    rfl

theorem continuous_unroll (b : Travel g) (i : Fin m) : Continuous (unroll b i) := by
  have con (k : ℤ) : ContinuousOn (unroll b i) (Icc (k : ℝ) (k + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : Icc (k : ℝ) (k + 1) → I := fun s =>
      ⟨s.val - k, by constructor <;> linarith [s.property.1, s.property.2]⟩
    have ca : Continuous a := by unfold a; fun_prop
    have he : (Icc (k : ℝ) (k + 1)).domRestrict (unroll b i) =
        (fun t => (b (a t)).val ((g ^ k) i)) := by
      funext t
      have e := unroll_add b i (a t).val k
      rw [show (a t).val + k = t.val from sub_add_cancel .., unroll_unit] at e
      exact e
    rw [he]
    exact (continuous_apply _).comp (continuous_subtypeVal.comp (b.continuous.comp ca))
  rw [continuous_iff_continuousAt]
  intro x
  rcases (Int.floor_le x).eq_or_lt with he | hl
  · rw [← he]
    let k := ⌊x⌋
    have h₁ := con (k - 1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h₁
    have h₂ := con k
    have hu := (h₁ k ⟨by linarith, le_rfl⟩).union (h₂ k ⟨le_rfl, by linarith⟩)
    rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hu
    exact hu.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · exact (con ⌊x⌋).continuousAt (Icc_mem_nhds hl (Int.lt_floor_add_one x))

def revolve (b : Travel g) (i : Fin m) (t : ℝ) : E3 :=
  tube ((t : Turn), unroll b i t)

theorem revolve_unit (b : Travel g) (i : Fin m) (t : I) :
    revolve b i t.val = strandPoint b t i := by
  rw [revolve, unroll_unit]
  rfl

theorem revolve_add (b : Travel g) (i : Fin m) (t : ℝ) (k : ℤ) :
    revolve b i (t + k) = revolve b ((g ^ k) i) t := by
  rw [revolve, turn_eq_iff.mpr (show ∃ n : ℤ, t + k = t + n from ⟨k, rfl⟩),
      unroll_add, revolve]

theorem continuous_revolve (b : Travel g) (i : Fin m) : Continuous (revolve b i) :=
  continuous_tube.comp ((AddCircle.continuous_mk' _).prodMk (continuous_unroll b i))

theorem revolve_eq_iff (b : Travel g) (i j : Fin m) (s t : ℝ) :
    revolve b i s = revolve b j t ↔ ∃ k : ℤ, s = t + k ∧ (g ^ k) i = j := by
  constructor
  · intro he
    have ht : (s : Turn) = (t : Turn) := (Prod.mk.inj (tube_injective he)).1
    obtain ⟨k, rfl⟩ := turn_eq_iff.mp ht
    rw [revolve_add] at he
    refine ⟨k, rfl, (g ^ ⌊t⌋).injective ?_⟩
    exact (b (phase t)).property (Prod.mk.inj (tube_injective he)).2
  · rintro ⟨k, rfl, rfl⟩
    exact revolve_add b i t k

abbrev Component (g : Perm m) := Quotient (Equiv.Perm.SameCycle.setoid g)

instance (g : Perm m) : DiscreteTopology (Component g) :=
  discreteTopology_iff_isOpen_singleton.mpr (fun c =>
    isOpen_discrete ((Quotient.mk (Equiv.Perm.SameCycle.setoid g)) ⁻¹' {c}))

def component (g : Perm m) (i : Fin m) : Component g := Quotient.mk _ i

theorem component_eq_iff (g : Perm m) (i j : Fin m) :
    component g i = component g j ↔ g.SameCycle i j :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := Equiv.Perm.SameCycle.setoid g) h⟩

@[simp] theorem component_out (c : Component g) : component g c.out = c := Quotient.out_eq c

@[simp] theorem component_zpow (g : Perm m) (i : Fin m) (k : ℤ) :
    component g ((g ^ k) i) = component g i := (component_eq_iff _ _ _).mpr
  (Equiv.Perm.SameCycle.symm ⟨k, rfl⟩)

def turns (c : Component g) : ℕ := MulAction.period g c.out

theorem turns_pos (c : Component g) : 0 < turns c := by
  change 0 < minimalPeriod g c.out
  rw [minimalPeriod_pos_iff_mem_periodicPts, injective_iff_periodicPts_eq_univ.mp g.injective]
  trivial

theorem turns_fix_iff (c : Component g) (k : ℤ) :
    (g ^ k) c.out = c.out ↔ (turns c : ℤ) ∣ k :=
  MulAction.zpow_smul_eq_iff_period_dvd (g := g) (a := c.out)

end LeanK6.Divisibility.SpatialBraid
end

