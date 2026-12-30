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

public import LeanK6.LinkInvariants.Annulus.Legs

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
open Leg
variable {es : List (Event m)} {e f : Event m} {A B : Leg m}

def SameXY (x y : E3) := x 0 = y 0 ∧ x 1 = y 1

theorem SameXY.symm {x y : E3} (h : SameXY x y) : SameXY y x := ⟨h.1.symm,h.2.symm⟩

theorem band_eq (hs : s ∈ band) (ht : t ∈ band) (e : (s : Turn) = (t : Turn)) : s = t := by
  obtain ⟨k,hk⟩ := turn_eq_iff.mp e
  have x : -(1 : ℝ) < k := by linarith [hs.1,ht.2]
  have y : (k : ℝ) < 1 := by linarith [hs.2,ht.1]
  have x' : -1 < k := by exact_mod_cast x
  have y' : k < 1 := by exact_mod_cast y
  rw [show k = 0 by omega,Int.cast_zero,add_zero] at hk
  exact hk

theorem wave_same (hs : s ∈ band) (ht : t ∈ band) (h : 0 < ε)
    (e : SameXY (wave b ε i s) (wave b ε j t)) :
    s = t ∧ (unroll b i s).re = (unroll b j t).re := by
  have p : plane (wave b ε i s) = plane (wave b ε j t) := Complex.ext e.1 e.2
  have u := band_eq hs ht (plane_turn p)
  subst t
  refine ⟨rfl,mul_left_cancel₀ h.ne' (Real.exp_injective ?_)⟩
  have eq := congrArg norm p
  unfold wave at eq
  rw [radius_tube,radius_tube] at eq
  exact eq

theorem right_same (h : Thin b ε es) (hs : s ∈ band) (ht : t ∈ band) (ne : i ≠ j)
    (p : SameXY (arc b ε (rise i) s) (arc b ε (rise j) t)) :
    ∃ e ∈ es, s = moment e ∧ t = moment e ∧
      ((i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left)) := by
  obtain ⟨rfl,u⟩ := wave_same hs ht h.pos p
  rcases le_or_gt s 0 with l|l
  · rw [quick_before _ _ ⟨hs.1,l⟩,quick_before _ _ ⟨hs.1,l⟩] at u
    exact (ne (horizontal_injective _ u)).elim
  rcases le_or_gt (1/8) s with r|r
  · have sr : s ∈ Icc (1/8) 1 := ⟨r,by linarith [hs.2]⟩
    rw [quick_after _ _ sr,quick_after _ _ sr] at u
    exact (ne (g.injective (horizontal_injective _ u))).elim
  let τ : unitInterval := ⟨8*s,by constructor <;> linarith⟩
  have u' : horizontal (b τ) i = horizontal (b τ) j := by
    rw [quick_mid _ _ ⟨l.le,r.le⟩,quick_mid _ _ ⟨l.le,r.le⟩,
      show 8*s = τ.val by rfl, unroll_unit, unroll_unit] at u
    exact u
  obtain ⟨e,he,ee⟩ := h.transcript.complete _ _ _ ne u'
  have sm : s = moment e := by rw [moment,ee]; dsimp [τ]; ring
  exact ⟨e,he,sm,sm,(h.transcript.checked e he).unique i j ne (by rwa [ee])⟩

theorem left_same (h : 0 < ε) (hs : s ∈ band) (ht : t ∈ band)
    (p : SameXY (arc b ε (fall i) s) (arc b ε (fall j) t)) : i = j := by
  have a : plane (arc b ε (fall i) s) = plane (arc b ε (fall j) t) := Complex.ext p.1 p.2
  have k (i : Fin m) {z : ℝ} (hz : z ∈ band) :
      ‖plane (arc b ε (fall i) z)‖ = reach ε i := by
    change ‖plane (tube _)‖ = _
    rw [radius_tube]
    change rad (quick b) ε (g.symm i) (1/2-z) = _
    rw [rad_after _ _ _ (by constructor <;> linarith [hz.1,hz.2]),Equiv.apply_symm_apply]
  exact (reach_mono h).injective ((k i hs).symm.trans ((congrArg norm a).trans (k j ht)))

theorem center_tie (c : Crossing b e) (ε : ℝ) :
    SameXY (arc b ε (rise e.left) (moment e)) (arc b ε (rise e.right) (moment e)) := by
  have hx : (unroll (quick b) e.left (moment e)).re = (unroll (quick b) e.right (moment e)).re := by
    rw [quick_event,quick_event]
    exact c.tie.1.trans c.tie.2.symm
  simp only [SameXY,arc_rise,wave_x,wave_y,rad,hx,and_self]

end LeanK6.Divisibility.Annulus
end

