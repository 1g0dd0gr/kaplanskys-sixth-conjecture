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

public import LeanK6.LinkInvariants.FramingMotion.PathDelta

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

local notation "J" => unitInterval

structure LoggedMotion (D W : J → ℝ → E3) (p q : ℝ → ℂ) : Prop extends Motion D W where
  start : RegularDirection (D 0)
  finish : RegularDirection (D 1)
  left : Continuous p
  right : Continuous q
  startLog : ∀ t, Complex.exp (p t) = normalLoop (D 0) (W 0) t
  endLog : ∀ t, Complex.exp (q t) = normalLoop (D 1) (W 1) t

def drift (D W : J → ℝ → E3) (p q : ℝ → ℂ) (s : ℝ) (T : J → ℝ) : ℂ :=
  q (T 1) + Complex.log (hemiCut s (D 1 (T 1))) -
    (p (T 0) + Complex.log (hemiCut s (D 0 (T 0)))) -
    pathDelta (fun u => hemiGauge s (D u (T u)) (W u (T u)))

variable {D W : J → ℝ → E3} {p q : ℝ → ℂ} {s : ℝ}

theorem Motion.direction_ne (h : Motion D W) (u : J) (t : ℝ) : D u t ≠ 0 :=
  (h.transverse u t).ne_zero 0

theorem segment_log {d w : ℝ → E3} {f : ℝ → ℂ} {T : J → ℝ}
    (hd : RegularDirection d) (hf : Continuous f)
    (he : ∀ t, Complex.exp (f t) = normalLoop d w t) (ht : Continuous T)
    (hs : ∀ t, 0 ≤ s * d (T t) 1) :
    Continuous (fun t => f (T t) + Complex.log (hemiCut s (d (T t)))) ∧
      ∀ t, Complex.exp (f (T t) + Complex.log (hemiCut s (d (T t)))) =
        hemiGauge s (d (T t)) (w (T t)) := by
  have hm (t : J) := hemiCut_mem (hd.nonvertical _) (hs t)
  refine ⟨(hf.comp ht).add (((continuous_hemiCut s).comp (hd.continuous.comp ht)).clog hm),?_⟩
  intro t
  rw [Complex.exp_add,he,Complex.exp_log (Complex.slitPlane_ne_zero (hm t)),normalLoop,
    normalCoord_mul_hemiCut (hd.nonvertical _)]

theorem LoggedMotion.drift_segment (h : LoggedMotion D W p q) {T : J → J → ℝ}
    (ht : Continuous (uncurry T)) (hs : s ≠ 0) (hy : ∀ u t, 0 ≤ s * D u (T u t) 1) :
    drift D W p q s (fun u => T u 1) = drift D W p q s (fun u => T u 0) := by
  have hc (u : J) : Continuous (T u) := ht.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hp,he⟩ := segment_log h.start h.left h.startLog (hc 0) (hy 0)
  obtain ⟨hq,hj⟩ := segment_log h.finish h.right h.endLog (hc 1) (hy 1)
  have hd : Continuous fun x : J × J => D x.1 (T x.1 x.2) :=
    h.direction.comp (continuous_fst.prodMk ht)
  have hw : Continuous fun x : J × J => W x.1 (T x.1 x.2) :=
    h.field.comp (continuous_fst.prodMk ht)
  exact rectangle_delta (F := fun u t => hemiGauge s (D u (T u t)) (W u (T u t)))
    (continuous_hemiGauge s hd hw (fun x => h.direction_ne x.1 _))
    (fun u t => hemiGauge_ne (h.transverse u _) hs (hy u t)) hp hq he hj

theorem LoggedMotion.drift_jump (h : LoggedMotion D W p q) {T : J → ℝ}
    (ht : Continuous T) (hy : ∀ u, D u (T u) 1 = 0) :
    drift D W p q 1 T - drift D W p q (-1) T =
      logTurn (poleIndex (fun u => D u (T u))) := by
  have hd : Continuous fun u => D u (T u) := h.direction.comp (continuous_id.prodMk ht)
  have hw : Continuous fun u => W u (T u) := h.field.comp (continuous_id.prodMk ht)
  have hn (u : J) := h.direction_ne u (T u)
  have hmul := pathDelta_mul (continuous_horizontalRatio hd hn hy)
    (fun u => horizontalRatio_ne (hn u) (hy u))
    (continuous_hemiGauge 1 hd hw hn)
    (fun u => hemiGauge_ne (h.transverse u (T u)) one_ne_zero (by simp [hy u]))
  have he (u : J) := horizontalRatio_gauge (hn u) (hy u) (W u (T u))
  simp only [he] at hmul
  rw [logTurn_poleIndex hd hn hy (h.start.nonvertical _) (h.finish.nonvertical _)]
  unfold drift principalRatio
  rw [hmul]
  abel

theorem LoggedMotion.drift_period (h : LoggedMotion D W p q)
    {i j : ℤ} (hi : ∀ t, p (t+1) = p t + logTurn i) (hj : ∀ t, q (t+1) = q t + logTurn j)
    (s : ℝ) :
    drift D W p q s (fun _ => 1) - drift D W p q s (fun _ => 0) = logTurn (j-i) := by
  have hd (u : J) : D u 1 = D u 0 := by simpa using h.periodic u 0
  have hw (u : J) : W u 1 = W u 0 := by simpa using h.field_periodic u 0
  have hp : p 1 = p 0 + logTurn i := by simpa using hi 0
  have hq : q 1 = q 0 + logTurn j := by simpa using hj 0
  simp only [drift,hd,hw,hp,hq,logTurn,Int.cast_sub,sub_mul]
  abel

end LeanK6.Divisibility.FramingMotion
