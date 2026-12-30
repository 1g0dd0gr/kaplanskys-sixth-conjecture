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
public import LeanK6.LinkInvariants.ClosedBraids.Projection
public import LeanK6.LinkInvariants.Framing.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Set Topology Filter
open LeanK6.Divisibility.Framing (detXY)
open scoped unitInterval ContDiff Real

variable {g : Perm m} {b : Travel g} {e : Event m}

theorem oriented_strand (b : Travel g) (i : Fin m) :
    ∃ k : ℤ, ∀ t : ℝ, revolve b i t =
      circuit b (component g i) ((t + k) / turns (component g i)) := by
  let c := component g i
  obtain ⟨k, hk⟩ := (component_eq_iff g c.out i).mp (component_out c)
  have hn : (turns c : ℝ) ≠ 0 := by exact_mod_cast (turns_pos c).ne'
  refine ⟨k, fun t => ?_⟩
  change _ = revolve b c.out (turns c * ((t + k) / turns c))
  rw [mul_div_cancel₀ _ hn, revolve_add, hk]

theorem smooth_revolve (hb : Smooth b) (i : Fin m) : ContDiff ℝ ∞ (revolve b i) := by
  obtain ⟨k, hk⟩ := oriented_strand b i
  rw [funext hk]
  exact (smooth_circuit hb _).comp ((contDiff_id.add contDiff_const).div_const _)

theorem Crossing.radial_slopes (h : Crossing b e) :
    ∃ v : ℝ, 0 < v ∧
      HasDerivAt (fun s => (unroll b e.left s).re) v e.time.val ∧
      HasDerivAt (fun s => (unroll b e.right s).re) (-v) e.time.val := by
  obtain ⟨δ, v, hd, hv, hl, hr, hp⟩ := h.transverse
  have he : ∀ᶠ s : ℝ in 𝓝 e.time.val,
      (unroll b e.left s).re = e.center + v * (s - e.time.val) ∧
      (unroll b e.right s).re = e.center - v * (s - e.time.val) := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨δ, hd, ?_⟩
    intro s hs
    rw [Real.dist_eq] at hs
    have ht := abs_lt.mp hs
    let t : I := ⟨s, by constructor <;> linarith⟩
    rw [show s = t.val from rfl, unroll_unit, unroll_unit]
    exact hp t hs
  have hd' : HasDerivAt (fun s => v * (s - e.time.val)) v e.time.val := by
    simpa only [mul_one] using ((hasDerivAt_id' _).sub_const e.time.val).const_mul v
  exact ⟨v, hv, (hd'.const_add e.center).congr_of_eventuallyEq (he.mono fun _ h => h.1),
    (hd'.const_sub e.center).congr_of_eventuallyEq (he.mono fun _ h => h.2)⟩

theorem derivative_xy (hb : Smooth b) {i : Fin m} {t v : ℝ}
    (h : HasDerivAt (fun s => (unroll b i s).re) v t) :
    let R := Real.exp (unroll b i t).re
    let θ := 2 * π * t
    deriv (revolve b i) t 0 = R * v * Real.cos θ + R * (-Real.sin θ * (2 * π)) ∧
    deriv (revolve b i) t 1 = R * v * Real.sin θ + R * (Real.cos θ * (2 * π)) := by
  have hd := ((contDiff_infty_iff_deriv.mp (smooth_revolve hb i)).1 t).hasDerivAt
  have hxy (j : Fin 3) : HasDerivAt (fun s => revolve b i s j) (deriv (revolve b i) t j) t :=
    ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd)
  have ht : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2*π)
  have hx (s : ℝ) : revolve b i s 0 = Real.exp (unroll b i s).re * Real.cos (2*π*s) := by
    change (polar _).re = _
    simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hy (s : ℝ) : revolve b i s 1 = Real.exp (unroll b i s).re * Real.sin (2*π*s) := by
    change (polar _).im = _
    simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact ⟨(hxy 0).unique ((h.exp.fun_mul ht.cos).congr_of_eventuallyEq
    (Eventually.of_forall hx)), (hxy 1).unique ((h.exp.fun_mul ht.sin).congr_of_eventuallyEq
    (Eventually.of_forall hy))⟩

theorem Crossing.planar_transverse (h : Crossing b e) (hb : Smooth b) :
    0 < detXY (deriv (revolve b e.left) e.time.val) (deriv (revolve b e.right) e.time.val) := by
  obtain ⟨v, hv, hl, hr⟩ := h.radial_slopes
  obtain ⟨hx, hy⟩ := derivative_xy hb hl
  obtain ⟨hx', hy'⟩ := derivative_xy hb hr
  have he : (unroll b e.left e.time.val).re = (unroll b e.right e.time.val).re := by
    rw [unroll_unit, unroll_unit]
    exact h.tie.1.trans h.tie.2.symm
  rw [detXY, hx, hy, hx', hy', he]
  let R := Real.exp (unroll b e.right e.time.val).re
  let θ := 2 * π * e.time.val
  have hR : 0 < R := Real.exp_pos _
  have hp : 0 < 4 * π * R^2 * v := by positivity
  apply hp.trans_eq
  dsimp [R, θ]
  linear_combination
    -(4 * π * Real.exp (unroll b e.right e.time.val).re ^ 2 * v) *
      Real.sin_sq_add_cos_sq (2 * π * e.time.val)

def crossingDet (b : Travel g) (e : Event m) : ℝ :=
  let L := deriv (revolve b e.left) e.time.val
  let R := deriv (revolve b e.right) e.time.val
  if strandPoint b e.time e.right 2 < strandPoint b e.time e.left 2 then
    detXY L R
  else
    detXY R L

theorem Crossing.sign_geometry (h : Crossing b e) (hb : Smooth b) :
    (0 < crossingDet b e ↔ e.letter.over = true) ∧
    (crossingDet b e < 0 ↔ e.letter.over = false) := by
  have hp := h.planar_transverse hb
  have he (d v : E3) : detXY v d = -detXY d v := by unfold detXY; ring
  unfold crossingDet
  simp only [h.physical.2]
  cases ho : e.letter.over
  · rw [he (deriv (revolve b e.left) _) (deriv (revolve b e.right) _)]
    simp [hp, hp.le]
  · simp [hp, hp.not_gt]

end LeanK6.Divisibility.SpatialBraid
end

