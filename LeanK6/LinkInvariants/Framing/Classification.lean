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

public import LeanK6.LinkInvariants.Framing.Blackboard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set

structure RegularDirection (D : ℝ → E3) : Prop where
  continuous : Continuous D
  periodic : Periodic D 1
  nonvertical : ∀ t, Nonvertical (D t)

structure TransverseField (D V : ℝ → E3) : Prop where
  continuous : Continuous V
  periodic : Periodic V 1
  transverse : ∀ t, LinearIndependent ℝ ![D t, V t]

def FieldHomotopy (D V W : ℝ → E3) : Prop :=
  ∃ U : unitInterval → ℝ → E3, Continuous (uncurry U) ∧ (∀ u, Periodic (U u) 1) ∧
    (∀ u t, LinearIndependent ℝ ![D t, U u t]) ∧ U 0 = V ∧ U 1 = W

def normalLoop (D V : ℝ → E3) (t : ℝ) : ℂ := normalCoord (D t) (V t)

def correction (D V : ℝ → E3) : ℤ := winding (normalLoop D V)

def twistedBoard (D : ℝ → E3) (k : ℤ) (t : ℝ) : E3 := reassemble (D t) 0 (turns k t)

variable {D V W : ℝ → E3} {k : ℤ}

theorem twistedBoard_eq (D : ℝ → E3) (k : ℤ) (t : ℝ) :
    twistedBoard D k t =
      Real.cos (t * k * (2 * Real.pi)) • blackboard (D t) +
      Real.sin (t * k * (2 * Real.pi)) • quarterTurn (D t) := by
  rw [twistedBoard, reassemble, zero_smul, zero_add, turns_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

@[simp] theorem twistedBoard_zero (D : ℝ → E3) : twistedBoard D 0 = blackboard ∘ D := by
  funext t
  simp [twistedBoard_eq]

theorem RegularDirection.normalLoop_twistedBoard (hD : RegularDirection D) (k : ℤ) :
    normalLoop D (twistedBoard D k) = turns k :=
  funext fun t => normalCoord_reassemble (hD.nonvertical t) 0 (turns k t)

theorem RegularDirection.correction_twistedBoard (hD : RegularDirection D) (k : ℤ) :
    correction D (twistedBoard D k) = k := by
  rw [correction, hD.normalLoop_twistedBoard, winding_turns]

theorem RegularDirection.transverse_twistedBoard (hD : RegularDirection D) (k : ℤ) :
    TransverseField D (twistedBoard D k) := by
  constructor
  · exact continuous_reassemble hD.continuous hD.nonvertical continuous_const
      (show Continuous (turns k) by unfold turns; fun_prop)
  · intro t
    have h : turns k (t + 1) = turns k t := by
      simp [turns, add_mul, Complex.exp_add]
    rw [twistedBoard, hD.periodic, h, twistedBoard]
  · intro t
    rw [transverse_iff (hD.nonvertical t), ← normalLoop, hD.normalLoop_twistedBoard]
    exact Complex.exp_ne_zero _

theorem RegularDirection.hasWinding (hD : RegularDirection D) (hV : TransverseField D V) :
    HasWinding (normalLoop D V) (correction D V) := by
  apply hasWinding_winding
  · exact continuous_normalCoord hD.continuous hD.nonvertical hV.continuous
  · intro t
    rw [normalLoop, hD.periodic, hV.periodic, normalLoop]
  · exact fun t => (transverse_iff (hD.nonvertical t)).mp (hV.transverse t)

theorem correction_invariant {d v : unitInterval → ℝ → E3}
    (hd : Continuous (uncurry d)) (hv : Continuous (uncurry v))
    (hp : ∀ u, Periodic (d u) 1) (hq : ∀ u, Periodic (v u) 1)
    (hn : ∀ u t, Nonvertical (d u t))
    (ht : ∀ u t, LinearIndependent ℝ ![d u t, v u t]) (s t : unitInterval) :
    correction (d s) (v s) = correction (d t) (v t) := by
  obtain ⟨k, hk⟩ := winding_homotopy (Z := fun u => normalLoop (d u) (v u))
    (continuous_normalCoord hd (fun x => hn x.1 x.2) hv)
    (by intro u a; rw [normalLoop, hp u, hq u, normalLoop])
    (fun u a => (transverse_iff (hn u a)).mp (ht u a))
  exact (hk s).winding_eq.trans (hk t).winding_eq.symm

theorem FieldHomotopy.correction_eq (h : FieldHomotopy D V W) (hD : RegularDirection D) :
    correction D V = correction D W := by
  obtain ⟨U, hc, hp, ht, rfl, rfl⟩ := h
  exact correction_invariant (d := fun _ => D) (hD.continuous.comp continuous_snd)
    hc (fun _ => hD.periodic) hp (fun _ => hD.nonvertical) ht 0 1

theorem fieldHomotopy_iff (hD : RegularDirection D) (hV : TransverseField D V)
    (hW : TransverseField D W) :
    FieldHomotopy D V W ↔ correction D V = correction D W := by
  refine ⟨fun h => h.correction_eq hD, fun he => ?_⟩
  obtain ⟨Z, hc, hp, hn, h₀, h₁⟩ :=
    (hD.hasWinding hV).homotopy_to (he.symm ▸ hD.hasWinding hW : HasWinding _ (correction D V))
  let a (u : unitInterval) (t : ℝ) :=
    blend (tangential (D t) (V t)) (tangential (D t) (W t)) u.val
  let U (u : unitInterval) (t : ℝ) := reassemble (D t) (a u t) (Z u t)
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · have ha := continuous_tangential hD.continuous hD.nonvertical hV.continuous
    have hb := continuous_tangential hD.continuous hD.nonvertical hW.continuous
    have h : Continuous (uncurry a) :=
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (ha.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).smul (hb.comp continuous_snd))
    exact continuous_reassemble (hD.continuous.comp continuous_snd)
      (fun p => hD.nonvertical p.2) h hc
  · intro u t
    unfold U a
    rw [hD.periodic, hV.periodic, hW.periodic, hp]
  · intro u t
    unfold U
    rw [transverse_iff (hD.nonvertical t), normalCoord_reassemble (hD.nonvertical t)]
    exact hn u t
  · funext t
    simp [U, a, h₀, normalLoop, reassemble_normalCoord (hD.nonvertical t)]
  · funext t
    simp [U, a, h₁, normalLoop, reassemble_normalCoord (hD.nonvertical t)]

theorem twist_iff (hD : RegularDirection D) (hV : TransverseField D V) (k : ℤ) :
    FieldHomotopy D V (twistedBoard D k) ↔ correction D V = k := by
  rw [fieldHomotopy_iff hD hV (hD.transverse_twistedBoard k), hD.correction_twistedBoard]

theorem unique_twist (hD : RegularDirection D) (hV : TransverseField D V) :
    ∃! k : ℤ, FieldHomotopy D V (twistedBoard D k) :=
  ⟨correction D V, (twist_iff hD hV _).mpr rfl,
    fun k h => ((twist_iff hD hV k).mp h).symm⟩

end LeanK6.Divisibility.Framing
