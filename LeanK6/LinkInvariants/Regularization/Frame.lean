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

public import LeanK6.LinkInvariants.Regularization.Sync
public import LeanK6.LinkInvariants.Regularization.Transversality
public import LeanK6.LinkInvariants.Framing.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {n : ℕ} [NeZero n] {v w : Fin n → E3} {ε : ℝ}

def synced (w : Fin n → E3) (ε : ℝ) := curve w ε ∘ sync n ε

theorem continuous_synced (w : Fin n → E3) (he : Width ε) : Continuous (synced w ε) :=
  (curve_smooth w he).continuous.comp (continuous_sync_right _ _)

theorem periodic_synced (w : Fin n → E3) (ε : ℝ) : Periodic (synced w ε) 1 :=
  periodic_sync (periodic_curve _ _) _ _

structure Compatible (v w : Fin n → E3) (ε : ℝ) : Prop where
  width : Width ε
  regular : ProjectedRegular v
  alignment : ∀ u t, LinearIndependent ℝ
    ![roundedDirection v t, linearPath (roundedField w) (synced w ε) u t]

theorem eventually_compatible (hv : ProjectedRegular v)
    (hw : TransverseField (roundedDirection v) (roundedField w)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Compatible v w ε := by
  suffices h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u t, LinearIndependent ℝ
      ![roundedDirection v t, linearPath (roundedField w) (synced w ε) u t] by
    filter_upwards [h, eventually_width] with ε h he
    exact ⟨he,hv,h⟩
  by_contra bad
  obtain ⟨a, ha, hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  simp only [not_forall] at hb
  choose u t ht using hb
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    (x := fun m => Int.fract (t m))
    (fun m => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ha' := ha.comp hφ.tendsto_atTop
  have h₀ := sync_limit w (ha'.mono_right nhdsWithin_le_nhds)
    (ha'.eventually eventually_width) hx
  have h₁ := tendsto_blend ((hw.continuous.tendsto x).comp hx) h₀
    (u := fun i => (u (φ i)).val) (Eventually.of_forall fun i => (u (φ i)).property)
  have h₂ := ((continuous_roundedDirection v).tendsto x).comp hx
  obtain ⟨m,hm⟩ := (transverse_eventually (hw.transverse x) h₂ h₁).exists
  have h (j : ℕ) : ¬ LinearIndependent ℝ ![roundedDirection v (Int.fract (t j)),
      linearPath (roundedField w) (synced w (a j)) (u j) (Int.fract (t j))] := by
    rw [periodic_fract (periodic_roundedDirection _),
      periodic_fract (periodic_linearPath hw.periodic (periodic_synced _ _) _)]
    exact ht j
  exact h (φ m) hm

namespace Compatible

variable (h : Compatible v w ε)

include h

theorem homotopy :
    FieldHomotopy (roundedDirection v) (roundedField w) (synced w ε) :=
  ⟨_, continuous_linearPath (continuous_roundedField _) (continuous_synced _ h.width),
    periodic_linearPath (periodic_roundedField _) (periodic_synced _ _), h.alignment,
    linearPath_zero _ _, linearPath_one _ _⟩

theorem direction : RegularDirection (deriv (curve v ε)) := regular_direction h.regular h.width

theorem transverse : TransverseField (deriv (curve v ε)) (curve w ε) := by
  refine ⟨(curve_smooth _ h.width).continuous, periodic_curve _ _, ?_⟩
  intro x
  obtain ⟨t,rfl⟩ := surjective_sync n ε x
  rw [deriv_sync _ h.width]
  simpa only [linearPath_one, synced, comp_apply] using h.alignment 1 t

theorem correction_eq :
    correction (deriv (curve v ε)) (curve w ε) = correction (roundedDirection v) (roundedField w) := by
  rw [h.homotopy.correction_eq h.regular.direction]
  obtain ⟨p, hp, he, hk⟩ := h.direction.hasWinding h.transverse
  symm
  apply HasWinding.winding_eq
  refine ⟨p ∘ sync n ε, hp.comp (continuous_sync_right _ _), ?_, ?_⟩
  · intro t
    rw [comp_apply, he, normalLoop, deriv_sync _ h.width, normalLoop]
    rfl
  · intro t
    rw [comp_apply, sync_add_one, hk, comp_apply]

theorem twist (k : ℤ) :
    FieldHomotopy (deriv (curve v ε)) (curve w ε) (twistedBoard (deriv (curve v ε)) k) ↔
      correction (roundedDirection v) (roundedField w) = k := by
  rw [twist_iff h.direction h.transverse, h.correction_eq]

end Compatible

open LeanK6.Divisibility.Spatial

structure FramedRounding {C : Type*} (v w : C → Fin n → E3) (ε : ℝ) : Prop
    extends Rounding v ε where
  compatible : ∀ i, Compatible (v i) (w i) ε

section Components
variable {C : Type*} {v w : C → Fin n → E3}

theorem eventually_framed [Finite C] (p : Polygon v)
    (hw : ∀ i, TransverseField (roundedDirection (v i)) (roundedField (w i))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), FramedRounding v w ε := by
  have h := eventually_all.mpr fun i => eventually_compatible (p.projected i) (hw i)
  filter_upwards [h, eventually_rounding p] with r hr hx
  exact ⟨hx,hr⟩

def SmoothCorrection (v w : C → Fin n → E3) (ε : ℝ) (k : C → ℤ) : Prop :=
  ∀ i, FieldHomotopy (deriv (curve (v i) ε)) (curve (w i) ε)
    (twistedBoard (deriv (curve (v i) ε)) (k i))

namespace FramedRounding

variable (h : FramedRounding v w ε)

def frame : LinkApprox.Framing h.toRounding.link where
  vector i := curve (w i) ε
  periodic _ := periodic_curve _ _
  smooth _ := curve_smooth _ h.toRounding.width
  transverse i := (h.compatible i).transverse.transverse

include h

theorem smooth_iff (k : C → ℤ) : SmoothCorrection v w ε k ↔ CorrectionWorks v w k := by
  unfold SmoothCorrection CorrectionWorks
  apply forall_congr'
  intro i
  rw [(h.compatible i).twist]
  exact (twist_iff (h.polygon.direction i)
    ⟨continuous_roundedField _, periodic_roundedField _,
      by simpa only [linearPath_zero] using (h.compatible i).alignment 0⟩ _).symm

theorem correction_iff {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {a : L.Avoids S}
    (hc : ProjectedFraming F S a v w) (k : C → ℤ) :
    SmoothCorrection v w ε k ↔ F.corrections S a v = k :=
  (h.smooth_iff k).trans (hc.works_iff k)

theorem unique_correction {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {a : L.Avoids S}
    (hc : ProjectedFraming F S a v w) : ∃! k : C → ℤ, SmoothCorrection v w ε k :=
  ⟨_, (h.correction_iff hc _).mpr rfl, fun k hk => ((h.correction_iff hc k).mp hk).symm⟩

end FramedRounding
end Components
end LeanK6.Divisibility.Regularization
