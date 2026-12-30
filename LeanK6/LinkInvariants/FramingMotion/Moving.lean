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

public import LeanK6.LinkInvariants.FramingMotion.Motion
public import LeanK6.LinkInvariants.SmoothApproximation.Limits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_stagger_moving {V : X → Fin n → E} {T : X → ℝ} {h : ℝ → ℝ}
    (hv : Continuous V) (ht : Continuous T)
    (hc : Continuous h) (h₀ : h 0 = 0) (h₁ : h 1 = 1) (hm : MapsTo h (Icc 0 1) (Icc 0 1)) :
    Continuous fun x => stagger (repeatVertices (V x)) h (T x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have ha (i : X → ℤ) : Tendsto
      (fun x => repeatVertices (V x) (i x) - repeatVertices (V p) (i x)) (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun x => norm_le_pi_norm (V x - V p) (vertexIndex n (i x)))
      (tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto p)))
  have he := tendsto_blend (ha fun x => ⌊T x⌋) (ha fun x => ⌊T x⌋ + 1)
    (u := fun x => h (Int.fract (T x)))
    (Eventually.of_forall fun _ => hm ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ht' := he.add (((continuous_stagger (repeatVertices (V p)) hc h₀ h₁ hm).comp ht).tendsto p)
  rw [zero_add] at ht'
  refine ht'.congr fun x => ?_
  simp only [comp_apply,stagger,blend]
  module

theorem continuous_velocity {V : X → Fin n → E} (hv : Continuous V) (k : Fin n) :
    Continuous fun x => velocity (V x) k := by
  unfold velocity edgeVector
  exact continuous_const.smul (((continuous_apply _).comp hv).sub ((continuous_apply _).comp hv))

theorem continuous_direction {V : X → Fin n → E} (hv : Continuous V) :
    Continuous (uncurry fun u => roundedDirection (V u)) := by
  apply continuous_stagger_moving
    (V := fun p : X × ℝ => fun k : Fin n => velocity (V p.1) (k-1))
    (T := fun p => (n : ℝ) * p.2) (h := cornerTime) _ (by fun_prop)
    (by unfold cornerTime; fun_prop) cornerTime_zero cornerTime_one cornerTime_maps
  exact continuous_pi fun k => (continuous_velocity hv (k-1)).comp continuous_fst

theorem continuous_field {V : X → Fin n → E} (hv : Continuous V) :
    Continuous (uncurry fun u => roundedField (V u)) :=
  continuous_stagger_moving (V := fun p : X × ℝ => V p.1)
    (T := fun p => (n : ℝ) * p.2) (h := edgeTime) (hv.comp continuous_fst) (by fun_prop)
    (by unfold edgeTime; fun_prop) edgeTime_zero edgeTime_one edgeTime_maps

theorem rounded_motion {V W : unitInterval → Fin n → E3}
    (hv : Continuous V) (hw : Continuous W)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (V u) t, roundedField (W u) t]) :
    Motion (fun u => roundedDirection (V u)) (fun u => roundedField (W u)) :=
  ⟨continuous_direction hv,continuous_field hw,fun _ => periodic_roundedDirection _,
    fun _ => periodic_roundedField _,ht⟩

variable {v w : Fin n → E3} {j : Fin 3}

theorem velocity_of_fixed (h : ∀ k, v k j = w k j) (i : Fin n) :
    velocity v i j = velocity w i j := by simp [velocity,edgeVector,h]

theorem direction_of_fixed (h : ∀ k, v k j = w k j) (t : ℝ) :
    roundedDirection v t j = roundedDirection w t j := by
  simp only [roundedDirection_cell,blend_apply,velocity_of_fixed h]

theorem NoFlat.of_fixed (hf : NoFlat v) (hy : ∀ k, w k 1 = v k 1) : NoFlat w := by
  intro k
  rw [hy,hy]
  exact hf k

theorem horizontalTime_of_fixed (hy : ∀ k, w k 1 = v k 1) (i : Fin n) :
    horizontalTime (velocity w (i-1)) (velocity w i) =
      horizontalTime (velocity v (i-1)) (velocity v i) := by
  simp only [horizontalTime,velocity_of_fixed hy]

theorem horizontalAt_of_fixed (hy : ∀ k, w k 1 = v k 1) (hj : ∀ k, w k j = v k j) (i : Fin n) :
    horizontalAt w i j = horizontalAt v i j := by
  simp only [horizontalAt,horizontal,blend_apply,horizontalTime_of_fixed hy,velocity_of_fixed hj]

end LeanK6.Divisibility.FramingMotion
