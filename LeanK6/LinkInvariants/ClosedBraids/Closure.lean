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
public import LeanK6.LinkInvariants.ClosedBraids.Periodic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Topology Set
open scoped unitInterval

variable {g : Perm m} {C : Type*}

theorem cycle_color {κ : Fin m → C} (h : g ∈ young κ) {i j : Fin m}
    (hij : g.SameCycle i j) : κ i = κ j := by
  obtain ⟨k, rfl⟩ := hij
  have e : κ ∘ (g ^ k) = κ := (young κ).zpow_mem h k
  exact (congrFun e i).symm

def color (κ : Fin m → C) (h : g ∈ young κ) : Component g → C :=
  Quotient.lift κ (fun _ _ h' => cycle_color h h')

@[simp] theorem color_component (κ : Fin m → C) (h : g ∈ young κ) (i : Fin m) :
    color κ h (component g i) = κ i := rfl

def circuit (b : Travel g) (c : Component g) (t : ℝ) : E3 :=
  revolve b c.out (turns c * t)

theorem continuous_circuit (b : Travel g) (c : Component g) : Continuous (circuit b c) :=
  (continuous_revolve _ _).comp (continuous_const.mul continuous_id)

theorem periodic_circuit (b : Travel g) (c : Component g) : Periodic (circuit b c) 1 := by
  intro t
  have e := (turns_fix_iff c (turns c)).mpr dvd_rfl
  have r := revolve_add b c.out (turns c * t) (turns c)
  rw [e, Int.cast_natCast] at r
  rw [circuit, mul_add, mul_one, r, circuit]

theorem circuits_embedded (b : Travel g) : Embedded (circuit b) := by
  intro c d s t he
  obtain ⟨k, hk, hp⟩ := (revolve_eq_iff b _ _ _ _).mp he
  have hcd : c = d := by
    rw [← component_out c, ← component_out d, component_eq_iff]
    exact ⟨k, hp⟩
  subst d
  obtain ⟨j, rfl⟩ := (turns_fix_iff c k).mp hp
  refine ⟨rfl, j, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_add] at hk
  exact mul_left_cancel₀ (show (turns c : ℝ) ≠ 0 by exact_mod_cast (turns_pos c).ne') hk

def closed (b : Travel g) : Circles (Component g) → E3 := onCircles (circuit b)

theorem closed_coe (b : Travel g) (c : Component g) (t : ℝ) :
    closed b (c, (t : Turn)) = revolve b c.out (turns c * t) :=
  onCircles_coe (periodic_circuit b) c t

theorem closed_embedding (b : Travel g) : IsClosedEmbedding (closed b) :=
  (continuous_onCircles (periodic_circuit b) (continuous_circuit b)).isClosedEmbedding
    ((circuits_embedded b).injective (periodic_circuit b))

theorem closed_orientation (b : Travel g) (c : Component g) (t : ℝ) :
    ∃ h : plane (closed b (c, (t : Turn))) ≠ 0,
      (unwind ⟨_, h⟩).1 = ((turns c * t : ℝ) : Turn) ∧ (0 : ℝ) < turns c := by
  rw [closed_coe, revolve]
  refine ⟨off_axis _, ?_, by exact_mod_cast turns_pos c⟩
  exact congrArg Prod.fst (unwind_around _)

theorem component_section (b : Travel g) (c : Component g) (t : I) (z : ℂ) :
    (∃ s : Turn, closed b (c, s) = tube ((t.val : Turn), z)) ↔
      ∃ i, component g i = c ∧ (b t).val i = z := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [closed_coe] at hs
    obtain ⟨k, hk⟩ := turn_eq_iff.mp (Prod.mk.inj (tube_injective hs)).1
    rw [hk, revolve_add, revolve_unit] at hs
    exact ⟨(g ^ k) c.out, by simp, (Prod.mk.inj (tube_injective hs)).2⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk⟩ := (component_eq_iff g c.out i).mp ((component_out c).trans hi.symm)
    have hn : (turns c : ℝ) ≠ 0 := by exact_mod_cast (turns_pos c).ne'
    refine ⟨(((t.val + k) / turns c : ℝ) : Turn), ?_⟩
    rw [closed_coe, mul_div_cancel₀ _ hn, revolve_add, hk, revolve_unit]
    rfl

theorem section_iff (b : Travel g) (t : I) (z : ℂ) :
    tube ((t.val : Turn), z) ∈ range (closed b) ↔ z ∈ range (b t).val := by
  constructor
  · rintro ⟨⟨c, s⟩, h⟩
    obtain ⟨i, _, e⟩ := (component_section b c t z).mp ⟨s, h⟩
    exact ⟨i, e⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, h⟩ := (component_section b _ t z).mpr ⟨i, rfl, hi⟩
    exact ⟨⟨_, s⟩, h⟩

def sphereClosed (S : Stereo) (b : Travel g) : Circles (Component g) → S3 :=
  S.toSphere ∘ closed b

theorem sphereClosed_embedding (S : Stereo) (b : Travel g) : IsClosedEmbedding (sphereClosed S b) :=
  (S.continuous_toSphere.comp (closed_embedding b).continuous).isClosedEmbedding
    (S.injective_toSphere.comp (closed_embedding b).injective)

theorem sphere_section_iff (S : Stereo) (b : Travel g) (t : I) (z : ℂ) :
    S.toSphere (tube ((t.val : Turn), z)) ∈ range (sphereClosed S b) ↔ z ∈ range (b t).val := by
  rw [← section_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, S.injective_toSphere hx⟩, fun ⟨x, hx⟩ => ⟨x, congrArg S.toSphere hx⟩⟩

theorem positive_chart : ∃ S : Stereo, S.Positive := by
  let L : SphereLink Empty := {
    curve := fun i => i.elim
    periodic := fun i => i.elim
    smooth := fun i => i.elim
    immersed := fun i => i.elim
    embedded := fun i => i.elim
    unit := fun i => i.elim }
  obtain ⟨S, hS, _⟩ := L.exists_positive_chart
  exact ⟨S, hS⟩

end LeanK6.Divisibility.SpatialBraid
end

