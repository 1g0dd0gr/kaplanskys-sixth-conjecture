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

public import LeanK6.LinkInvariants.FramingMotion.PoleSign
public import LeanK6.LinkInvariants.FramingMotion.Slopes
public import LeanK6.LinkInvariants.Regularization.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open LeanK6.Divisibility.Regularization (Width curve sync periodic_sync continuous_sync
  continuous_sync_right deriv_sync sync_add_one regular_direction)

local notation "J" => unitInterval

variable {n : ℕ} [NeZero n] {V : J → Fin n → E3} {W : J → ℝ → E3}

theorem Motion.change_angles (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1)) :
    ∃ θ : Fin n → J → ℝ, (∀ k, Continuous (θ k)) ∧
      (∀ k, extremum (V 0) k → ∀ u,
        horizontalAt (V u) k 0 = ‖horizontalAt (V u) k‖ * Real.cos (θ k u) ∧
        horizontalAt (V u) k 2 = ‖horizontalAt (V u) k‖ * Real.sin (θ k u)) ∧
      correction (roundedDirection (V 1)) (W 1) - correction (roundedDirection (V 0)) (W 0) =
        ∑ k, if extremum (V 0) k then sign (velocity (V 0) k 1) *
          (halfTurn (θ k 1) - halfTurn (θ k 0)) else 0 := by
  have hex (k : Fin n) : ∃ θ : J → ℝ, Continuous θ ∧ (extremum (V 0) k →
      (∀ u, horizontalAt (V u) k 0 = ‖horizontalAt (V u) k‖ * Real.cos (θ u) ∧
        horizontalAt (V u) k 2 = ‖horizontalAt (V u) k‖ * Real.sin (θ u)) ∧
      poleIndex (fun u => horizontalAt (V u) k) = halfTurn (θ 1) - halfTurn (θ 0)) := by
    by_cases he : extremum (V 0) k
    · obtain ⟨θ,hθ,hai,hpi⟩ := poleIndex_angle (continuous_horizontalAt hv hf he)
        (h.horizontalAt_ne hv hf he) (horizontalAt_y hf hv he)
        (blend_nonvertical (hr₀.corner k) _) (blend_nonvertical (hr₁.corner k) _)
      exact ⟨θ,hθ,fun _ => ⟨hai,hpi⟩⟩
    · exact ⟨fun _ => 0,continuous_const,fun e => (he e).elim⟩
  choose θ hc hθ using hex
  refine ⟨θ,hc,fun k he => (hθ k he).1,?_⟩
  rw [h.change_general hv hf hr₀ hr₁]
  apply Finset.sum_congr rfl
  intro k _
  rw [poleChange]
  split
  · next he => rw [(hθ k he).2]
  · rfl

variable {ε : J → ℝ} {v : Fin n → E3} {w : ℝ → E3} {δ : ℝ}

def aligned (n : ℕ) (ε : J → ℝ) (W : J → ℝ → E3) (u : J) : ℝ → E3 :=
  W u ∘ sync n (ε u)

theorem smooth_motion (hv : Continuous V) (hc : Continuous ε) (he : ∀ u, Width (ε u))
    (hw : Continuous (uncurry W)) (hp : ∀ u, Periodic (W u) 1)
    (ht : ∀ u t, LinearIndependent ℝ ![deriv (curve (V u) (ε u)) t, W u t]) :
    Motion (fun u => roundedDirection (V u)) (aligned n ε W) := by
  have hs : Continuous fun p : J × ℝ => sync n (ε p.1) p.2 :=
    (continuous_sync n).comp ((hc.comp continuous_fst).prodMk continuous_snd)
  refine ⟨continuous_direction hv,hw.comp (continuous_fst.prodMk hs),
    fun u => periodic_roundedDirection _,fun u => periodic_sync (hp u) _ _,fun u t => ?_⟩
  rw [← deriv_sync (V u) (he u)]
  exact ht u _

theorem correction_sync (hr : ProjectedRegular v) (he : Width δ)
    (hw : TransverseField (deriv (curve v δ)) w) :
    correction (deriv (curve v δ)) w = correction (roundedDirection v) (w ∘ sync n δ) := by
  obtain ⟨p,hp,hx,hk⟩ := (regular_direction hr he).hasWinding hw
  symm
  apply HasWinding.winding_eq
  refine ⟨p ∘ sync n δ, hp.comp (continuous_sync_right _ _), ?_, ?_⟩
  · intro t
    rw [comp_apply,hx,normalLoop,deriv_sync _ he,normalLoop]
    rfl
  · intro t
    rw [comp_apply,sync_add_one,hk,comp_apply]

theorem change_smooth (hv : Continuous V) (hc : Continuous ε) (he : ∀ u, Width (ε u))
    (hw : Continuous (uncurry W)) (hp : ∀ u, Periodic (W u) 1)
    (ht : ∀ u t, LinearIndependent ℝ ![deriv (curve (V u) (ε u)) t, W u t])
    (hf : ∀ u, NoFlat (V u)) (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1)) :
    correction (deriv (curve (V 1) (ε 1))) (W 1) -
    correction (deriv (curve (V 0) (ε 0))) (W 0) = ∑ k, poleChange V k := by
  have h (u : J) : TransverseField (deriv (curve (V u) (ε u))) (W u) :=
    ⟨hw.comp (continuous_const.prodMk continuous_id),hp u,ht u⟩
  rw [correction_sync hr₀ (he _) (h _),correction_sync hr₁ (he _) (h _)]
  exact (smooth_motion hv hc he hw hp ht).change_general hv hf hr₀ hr₁

theorem change_smooth_fixed {s r : J}
    (hv : Continuous V) (hc : Continuous ε) (he : ∀ u, Width (ε u))
    (hw : Continuous (uncurry W)) (hp : ∀ u, Periodic (W u) 1)
    (ht : ∀ u t, LinearIndependent ℝ ![deriv (curve (V u) (ε u)) t, W u t])
    (hy : ∀ u k, V u k 1 = V s k 1) (hz : ∀ u k, V u k 2 = V s k 2)
    (hr : ProjectedRegular (V s)) (hs : ProjectedRegular (V r)) (hf : NoFlat (V s)) :
    correction (deriv (curve (V r) (ε r))) (W r) -
    correction (deriv (curve (V s) (ε s))) (W s) = ∑ k, cornerChange (V s) (V r) k := by
  have h (u : J) : TransverseField (deriv (curve (V u) (ε u))) (W u) :=
    ⟨hw.comp (continuous_const.prodMk continuous_id),hp u,ht u⟩
  rw [correction_sync hr (he _) (h _),correction_sync hs (he _) (h _)]
  exact (smooth_motion hv hc he hw hp ht).change_vertices hy hz hr hs hf

end LeanK6.Divisibility.FramingMotion
