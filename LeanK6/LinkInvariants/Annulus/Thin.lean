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

public import LeanK6.LinkInvariants.Annulus.Climb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Annulus
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε : ℝ} {I J C : Type*} {l : Filter I} {D : Type}

variable {e f : Event m} {es : List (Event m)}

def moment (e : Event m) : ℝ := e.time.val / 8

def level (b : Travel g) (ε : ℝ) (e : Event m) := wave (quick b) ε e.left (moment e) 1

theorem moment_inside (h : Crossing b e) : moment e ∈ Ioo 0 (1/8) := by
  unfold moment
  constructor <;> linarith [h.inside.1,h.inside.2]

theorem moment_core (e : Event m) : moment e ∈ core := by
  unfold moment
  constructor <;> linarith [e.time.property.1,e.time.property.2]

theorem moment_mid (e : Event m) : moment e ∈ Icc 0 (1/8) := by
  unfold moment
  constructor <;> linarith [e.time.property.1,e.time.property.2]

theorem quick_event (b : Travel g) (e : Event m) (i : Fin m) :
    unroll (quick b) i (moment e) = (b e.time).val i := by
  rw [quick_mid _ _ (moment_mid e),moment,mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0),unroll_unit]

theorem continuous_level (b : Travel g) (e : Event m) : Continuous (fun ε => level b ε e) := by
  simp only [level,wave_y,rad]
  fun_prop

theorem level_zero (b : Travel g) (e : Event m) : level b 0 e = Real.sin (2*π*moment e) := by
  simp [level,wave_y,rad]

theorem level_pos (h : Crossing b e) (ε : ℝ) : 0 < level b ε e := by
  rw [level,wave_y]
  apply mul_pos (rad_pos ..)
  have e := sine_mono (show (0 : ℝ) ∈ band by norm_num [band]) (Ioo_subset_Icc_self (moment_core e))
    (moment_inside h).1
  simpa only [mul_zero,Real.sin_zero] using e

theorem level_limit (b : Travel g) (e : Event m) : level b 0 e < 1 := by
  rw [level_zero,← sine_top]
  exact sine_mono (Ioo_subset_Icc_self (moment_core e)) (by norm_num [band]) (moment_core e).2

theorem level_ascend (b : Travel g) (he : e.time.val < f.time.val) :
    level b 0 e < level b 0 f := by
  rw [level_zero,level_zero]
  exact sine_mono (Ioo_subset_Icc_self (moment_core e)) (Ioo_subset_Icc_self (moment_core f))
    (div_lt_div_of_pos_right he (by norm_num))

structure Thin (b : Travel g) (ε : ℝ) (es : List (Event m)) : Prop where
  pos : 0 < ε
  le : ε ≤ 1
  smooth : Smooth b
  transcript : Transcript b es
  rising : ∀ i s, s ∈ Icc 0 (1/8) → 0 < deriv (wave (quick b) ε i) s 1
  below : ∀ e ∈ es, level b ε e < 1
  order : es.Pairwise (fun e f => level b ε e < level b ε f)

theorem exists_thin (hb : Smooth b) (ht : Transcript b es) : ∃ ε, Thin b ε es := by
  have hi : ∀ᶠ ε in 𝓝 0, ∀ e ∈ es, level b ε e < 1 :=
    (eventually_all_finite (List.finite_toSet es)).mpr fun e _ =>
      (continuous_level b e).continuousAt.eventually (gt_mem_nhds (level_limit b e))
  have hm : ∀ᶠ ε in 𝓝 0, es.Pairwise (fun e f => level b ε e < level b ε f) := by
    simp only [List.pairwise_iff_get]
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · exact ((continuous_level b _).continuousAt.eventually_lt
        (continuous_level b _).continuousAt
        (level_ascend b ((List.pairwise_iff_get.mp ht.sorted) _ _ h))).mono fun _ a _ => a
    exact Eventually.of_forall fun _ he => (h he).elim
  have h := ((eventual_rise (smooth_quick hb)).and
    (hi.and (hm.and (gt_mem_nhds (zero_lt_one' ℝ))))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε, hε, ha, h1, h2, h3⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and h).exists
  exact ⟨ε,hε,le_of_lt h3,hb,ht,ha,h1,h2⟩

end LeanK6.Divisibility.Annulus
end

