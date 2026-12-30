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

public import LeanK6.LinkInvariants.Regularization.Shoulder
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

def center (n : ℕ) (t : ℝ) : ℤ := ⌊(n : ℝ) * t + 1 / 2⌋

def offset (n : ℕ) (t : ℝ) : ℝ := n * t - center n t

theorem offset_bound (n : ℕ) (t : ℝ) : |offset n t| ≤ 1 / 2 := by
  unfold offset center
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le ((n : ℝ) * t + 1 / 2),
    Int.lt_floor_add_one ((n : ℝ) * t + 1 / 2)]

theorem center_add_one (n : ℕ) (t : ℝ) : center n (t + 1) = center n t + n := by
  unfold center
  rw [show n * (t + 1) + 1 / 2 = n * t + 1 / 2 + ((n : ℤ) : ℝ) by
    rw [Int.cast_natCast]; ring, Int.floor_add_intCast]

theorem offset_add_one (n : ℕ) (t : ℝ) : offset n (t + 1) = offset n t := by
  unfold offset
  rw [center_add_one, Int.cast_add, Int.cast_natCast]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n]
  {ε x t : ℝ}

def patch (v : Fin n → E) (ε : ℝ) (k : Fin n) (x : ℝ) : E :=
  v k + x • edgeVector v (k - 1) + shoulder ε x • (edgeVector v k - edgeVector v (k - 1))

def curve (v : Fin n → E) (ε : ℝ) (t : ℝ) : E :=
  patch v ε (vertexIndex n (center n t)) (offset n t)

theorem periodic_curve (v : Fin n → E) (ε : ℝ) : Periodic (curve v ε) 1 := by
  intro t
  have he : vertexIndex n (center n t + n) = vertexIndex n (center n t) :=
    periodic_repeatVertices (id : Fin n → Fin n) (center n t)
  rw [curve, center_add_one, offset_add_one, he, curve]

theorem patch_left (v : Fin n → E) (k : Fin n) (he : 0 ≤ ε) (hx : x ≤ -ε) :
    patch v ε k x = blend (v (k - 1)) (v k) (1 + x) := by
  rw [patch, shoulder_left he hx, zero_smul, add_zero, edgeVector, sub_add_cancel, blend]
  module

theorem patch_right (v : Fin n → E) (k : Fin n) (he : 0 ≤ ε) (hx : ε ≤ x) :
    patch v ε k x = blend (v k) (v (k + 1)) x := by
  rw [patch, shoulder_right he hx, blend]
  unfold edgeVector
  module

theorem patch_smooth (v : Fin n → E) (k : Fin n) (he : 0 < ε) : ContDiff ℝ 1 (patch v ε k) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((shoulder_smooth he).smul contDiff_const)

theorem patch_derivative (v : Fin n → E) (k : Fin n) (he : 0 < ε) (x : ℝ) :
    HasDerivAt (patch v ε k) (blend (edgeVector v (k-1)) (edgeVector v k) (phase ε x)) x := by
  have h := (((hasDerivAt_id' x).smul_const (edgeVector v (k - 1))).const_add (v k)).fun_add
    ((shoulder_derivative he x).smul_const (edgeVector v k - edgeVector v (k - 1)))
  rw [show blend (edgeVector v (k-1)) (edgeVector v k) (phase ε x) =
    (1 : ℝ) • edgeVector v (k - 1) + phase ε x • (edgeVector v k - edgeVector v (k - 1))
    by unfold blend; module]
  exact h

theorem patch_limit (v : Fin n → E) (k : Fin n) {α : Type*} {l : Filter α} {r z : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ r i) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => patch v (r i) k (z i)) l (𝓝 (patch v 0 k x)) := by
  simp only [patch, shoulder_zero]
  exact (tendsto_const_nhds.add (hz.smul tendsto_const_nhds)).add
    ((shoulder_limit hr hn hz).smul tendsto_const_nhds)

theorem curve_chart (v : Fin n → E) (he : ε ∈ Icc (0 : ℝ) (1 / 4)) (k : ℤ)
    (ht : |(n : ℝ) * t - k| ≤ 3 / 4) :
    curve v ε t = patch v ε (vertexIndex n k) (n * t - k) := by
  obtain ⟨h₀,h₁⟩ := he
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  have h := offset_bound n t
  unfold offset at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have hlo : k - 2 < center n t := by
    exact_mod_cast (show (k : ℝ) - 2 < center n t by linarith)
  have hhi : center n t < k + 2 := by
    exact_mod_cast (show (center n t : ℝ) < k + 2 by linarith)
  unfold curve offset
  rcases (show center n t = k ∨ center n t = k + 1 ∨ center n t = k - 1 by omega)
    with hk | hk | hk
  · rw [hk]
  · rw [hk, Int.cast_add, Int.cast_one] at hl hr ⊢
    rw [patch_left _ _ h₀ (by linarith), patch_right _ _ h₀ (by linarith),
      index_succ, add_sub_cancel_right, show 1 + (n * t - (k + 1)) = n * t - k by ring]
  · rw [hk, Int.cast_sub, Int.cast_one] at hl hr ⊢
    rw [patch_right _ _ h₀ (by linarith), patch_left _ _ h₀ (by linarith),
      index_pred, sub_add_cancel, show n * t - (k - 1) = 1 + (n * t - k) by ring]

theorem curve_local (v : Fin n → E) (he : Width ε) (k : ℤ)
    (ht : |(n : ℝ) * t - k| < 3 / 4) :
    curve v ε =ᶠ[𝓝 t] (patch v ε (vertexIndex n k) ∘ fun x => n * x - k) := by
  have hc : Continuous (fun x : ℝ => |n * x - k|) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually (Iio_mem_nhds ht)] with y hy
  exact curve_chart _ ⟨he.1.le, he.2⟩ _ (le_of_lt hy)

theorem curve_smooth (v : Fin n → E) (he : Width ε) : ContDiff ℝ 1 (curve v ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hl := curve_local v he (center n t) (t := t)
    (lt_of_le_of_lt (offset_bound n t) (by norm_num))
  exact ((patch_smooth v _ he.1).contDiffAt.comp t
    (show ContDiffAt ℝ 1 (fun x : ℝ => n * x - center n t) t by fun_prop)).congr_of_eventuallyEq hl

theorem curve_deriv_at (v : Fin n → E) (he : Width ε) (k : ℤ)
    (ht : |(n : ℝ) * t - k| < 3 / 4) :
    deriv (curve v ε) t =
      blend (velocity v (vertexIndex n k - 1)) (velocity v (vertexIndex n k))
        (phase ε (n * t - k)) := by
  have hd : HasDerivAt (fun s : ℝ => n * s - k) (n : ℝ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (k : ℝ)
  have hd' := ((patch_derivative v (vertexIndex n k) he.1 _).scomp t hd).congr_of_eventuallyEq
    (curve_local v he k ht)
  rw [hd'.deriv]
  unfold velocity blend
  module

theorem curve_deriv (v : Fin n → E) (he : Width ε) (t : ℝ) :
    deriv (curve v ε) t =
      blend (velocity v (vertexIndex n (center n t) - 1)) (velocity v (vertexIndex n (center n t)))
        (phase ε (offset n t)) :=
  curve_deriv_at _ he _ (lt_of_le_of_lt (offset_bound n t) (by norm_num))

end LeanK6.Divisibility.Regularization
