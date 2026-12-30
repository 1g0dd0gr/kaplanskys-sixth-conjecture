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

public import LeanK6.LinkInvariants.Regularization.Diagram

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial Set Function Filter Topology

variable {a b x u ε : ℝ}

theorem ratio_mem (h : a * b < 0) : a / (a - b) ∈ Ioo (0 : ℝ) 1 := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hp : 0 < a - b := by linarith
    exact ⟨div_pos ha hp, (div_lt_one hp).mpr (by linarith)⟩
  · have hp : a - b < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg ha hp, (div_lt_one_of_neg hp).mpr (by linarith)⟩

theorem linear_root (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * b = 0 ↔ a * b < 0 ∧ u = a / (a - b) := by
  constructor
  · intro h
    have hne : a - b ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e] at h
      exact hb (by linarith)
    have h₁ : u < 1 := lt_of_le_of_ne hu.2 (by rintro rfl; simp [hb] at h)
    have hl := mul_pos (sub_pos.mpr h₁) (sq_pos_of_ne_zero ha)
    refine ⟨?_,(eq_div_iff hne).mpr (by linarith)⟩
    by_contra! he
    linarith only [hl, mul_nonneg hu.1 he, congrArg (fun r => r * a) h]
  · rintro ⟨hm,rfl⟩
    have hne : a - b ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e] at hm
      nlinarith
    field_simp
    ring

def turningOffset (a b ε : ℝ) := 2 * ε * (a / (a - b)) - ε

theorem turningOffset_lt (h : a * b < 0) (he : 0 < ε) :
    |turningOffset a b ε| < ε := by
  obtain ⟨ha,hb⟩ := ratio_mem h
  unfold turningOffset
  rw [abs_lt]
  constructor <;> nlinarith

theorem phase_root (ha : a ≠ 0) (hb : b ≠ 0) (he : 0 < ε) :
    (1 - phase ε x) * a + phase ε x * b = 0 ↔ a * b < 0 ∧ x = turningOffset a b ε := by
  rw [linear_root ha hb (phase_mem he x)]
  apply and_congr_right
  intro h
  have hl := turningOffset_lt h he
  have hr := ratio_mem h
  constructor
  · intro hp
    have hx : |x| ≤ ε := by
      by_contra! hn
      rcases lt_abs.mp hn with hh | hh
      · rw [phase_right he hh.le] at hp
        exact hr.2.ne hp.symm
      · rw [phase_left he (by linarith)] at hp
        exact hr.1.ne hp
    rw [phase_middle he hx, div_eq_iff (by positivity : 2 * ε ≠ 0)] at hp
    unfold turningOffset
    linarith
  · rintro rfl
    rw [phase_middle he hl.le, turningOffset, sub_add_cancel, mul_div_cancel_left₀ _ (by positivity)]

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3} {i : C} {t : ℝ}

def height (v : C → Fin n → E3) (ε : ℝ) (i : C) (t : ℝ) : ℝ := curve (v i) ε t 1

def incoming (v : C → Fin n → E3) (p : Vertex C n) : ℝ := edgeVector (v p.1) (p.2 - 1) 1

def outgoing (v : C → Fin n → E3) (p : Vertex C n) : ℝ := edgeVector (v p.1) p.2 1

def hub (n : ℕ) [NeZero n] (i : C) (t : ℝ) : Vertex C n := (i, vertexIndex n (center n t))

def Turns (v : C → Fin n → E3) (p : Vertex C n) : Prop := incoming v p * outgoing v p < 0

theorem outgoing_ne (p : Polygon v) (j : Vertex C n) : outgoing v j ≠ 0 :=
  sub_ne_zero.mpr (p.diff j).symm

theorem incoming_ne (p : Polygon v) (j : Vertex C n) : incoming v j ≠ 0 :=
  outgoing_ne p (j.1,j.2 - 1)

theorem height_deriv_at (v : C → Fin n → E3) (he : Width ε) (i : C) (k : ℤ)
    (ht : |n * t - k| < 3 / 4) :
    deriv (height v ε i) t =
      n * ((1 - phase ε (n * t - k)) * incoming v (i,vertexIndex n k) +
        phase ε (n * t - k) * outgoing v (i,vertexIndex n k)) := by
  have hd : deriv (height v ε i) t = deriv (curve (v i) ε) t 1 :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t
      (((curve_smooth (v i) he).differentiable one_ne_zero) t).hasDerivAt).deriv
  rw [hd, curve_deriv_at _ he k ht]
  simp [incoming,outgoing,blend,velocity]
  ring

def marker (v : C → Fin n → E3) (ε : ℝ) (p : Vertex C n) : ℝ :=
  if incoming v p * outgoing v p < 0 then turningOffset (incoming v p) (outgoing v p) ε else 0

def markTime (v : C → Fin n → E3) (ε : ℝ) (p : Vertex C n) : ℝ :=
  (p.2.val + marker v ε p) / n

def markHeight (v : C → Fin n → E3) (ε : ℝ) (p : Vertex C n) : ℝ :=
  arc v p ε (marker v ε p) 1

theorem marker_lt (v : C → Fin n → E3) (he : 0 < ε) (p : Vertex C n) :
    |marker v ε p| < ε := by
  unfold marker
  split
  · exact turningOffset_lt (by assumption) he
  · rwa [abs_zero]

theorem mark_center (v : C → Fin n → E3) (he : Width ε) (p : Vertex C n) :
    center n (markTime v ε p) = (p.2.val : ℤ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hx := abs_lt.mp (marker_lt v he.1 p)
  rw [center, markTime, mul_div_cancel₀ _ hn, Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith [hx.1,hx.2,he.2]

theorem mark_slot (v : C → Fin n → E3) (he : Width ε) (p : Vertex C n) :
    hub n p.1 (markTime v ε p) = p ∧ offset n (markTime v ε p) = marker v ε p := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [hub, offset, mark_center _ he, vertexIndex_coe, Int.cast_natCast, markTime,
    mul_div_cancel₀ _ hn, add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem height_at_mark (v : C → Fin n → E3) (he : Width ε) (p : Vertex C n) :
    height v ε p.1 (markTime v ε p) = markHeight v ε p := by
  change arc v (hub n p.1 (markTime v ε p)) ε (offset n (markTime v ε p)) 1 = _
  rw [(mark_slot v he p).1,(mark_slot v he p).2]
  rfl

theorem critical_iff (p : Polygon v) (he : Width ε) (i : C) (t : ℝ) :
    deriv (height v ε i) t = 0 ↔
      Turns v (hub n i t) ∧ offset n t = marker v ε (hub n i t) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [height_deriv_at v he i (center n t) (lt_of_le_of_lt (offset_bound n t) (by norm_num)),
    mul_eq_zero, or_iff_right hn, phase_root (incoming_ne p _) (outgoing_ne p _) he.1]
  change Turns v (hub n i t) ∧ offset n t = _ ↔ _
  apply and_congr_right
  intro ht
  rw [marker, ite_eq_left (show incoming v (hub n i t) * outgoing v (hub n i t) < 0 from ht)]
  rfl

theorem mark_critical (q : Polygon v) (he : Width ε) (p : Vertex C n) :
    deriv (height v ε p.1) (markTime v ε p) = 0 ↔ Turns v p := by
  rw [critical_iff q he, (mark_slot v he p).1, (mark_slot v he p).2, and_iff_left rfl]

theorem mark_limit (v : C → Fin n → E3) (p : Vertex C n) :
    Tendsto (fun ε => markHeight v ε p) (𝓝[>] (0 : ℝ)) (𝓝 (yCoord v p)) := by
  have hn : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε := eventually_width.mono fun _ h => h.1.le
  have hs : Tendsto (fun ε => marker v ε p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact eventually_width.mono fun ε he => (Real.norm_eq_abs _).trans_le (marker_lt v he.1 p).le
  have ht : Tendsto (fun ε => arc v p ε (marker v ε p)) (𝓝[>] (0 : ℝ)) (𝓝 (arc v p 0 0)) :=
    patch_limit _ _ (tendsto_id.mono_left nhdsWithin_le_nhds) hn hs
  rw [arc_zero] at ht
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).tendsto _).comp ht

def curvatureY (v : C → Fin n → E3) (ε : ℝ) (p : Vertex C n) : ℝ :=
  n * ((n / (2 * ε)) * (outgoing v p - incoming v p))

theorem second_height (v : C → Fin n → E3) (he : Width ε)
    (ht : |offset n t| < ε) :
    HasDerivAt (deriv (height v ε i)) (curvatureY v ε (hub n i t)) t := by
  let k := center n t
  let p := hub n i t
  have hd : HasDerivAt (fun s : ℝ => n * s - (k : ℝ)) (n : ℝ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (k : ℝ)
  have hb := ((((hd.add_const ε).div_const (2 * ε)).mul_const (outgoing v p - incoming v p)).const_add
    (incoming v p)).const_mul (n : ℝ)
  apply hb.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => |n * s - (k : ℝ)|) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually (Iio_mem_nhds ht)] with s hs
  have hlt : |n * s - k| < ε := hs
  rw [height_deriv_at v he i k (by linarith [he.2]), phase_middle he.1 hlt.le]
  change n * ((1 - _) * incoming v p + _ * outgoing v p) = _
  ring

theorem curvatureY_ne (he : Width ε) {p : Vertex C n} (ht : Turns v p) :
    curvatureY v ε p ≠ 0 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have ha : 0 < ε := he.1
  have hne : outgoing v p - incoming v p ≠ 0 := by
    intro h
    unfold Turns at ht
    rw [sub_eq_zero.mp h] at ht
    nlinarith
  unfold curvatureY
  positivity

theorem critical_nondegenerate (p : Polygon v) (he : Width ε)
    (hc : deriv (height v ε i) t = 0) :
    HasDerivAt (deriv (height v ε i)) (curvatureY v ε (hub n i t)) t ∧
      curvatureY v ε (hub n i t) ≠ 0 := by
  obtain ⟨ha,hx⟩ := (critical_iff p he i t).mp hc
  exact ⟨second_height _ he (by rw [hx]; exact marker_lt _ he.1 _), curvatureY_ne he ha⟩

theorem Rounding.critical_unique (q : Rounding v ε) (hc : deriv (Regularization.height v ε i) t = 0) :
    Turns v (hub n i t) ∧ Regularization.height v ε i t = markHeight v ε (hub n i t) ∧
      ∃ m : ℤ, t = markTime v ε (hub n i t) + m := by
  obtain ⟨ha,hx⟩ := (critical_iff q.polygon q.width i t).mp hc
  have he : curve (v i) ε t = arc v (hub n i t) ε (marker v ε (hub n i t)) := by
    change arc v (hub n i t) ε (offset n t) = _
    rw [hx]
  refine ⟨ha,congrArg (fun d : E3 => d 1) he,?_⟩
  have hs := mark_slot v q.width (hub n i t)
  have hm : curve (v (hub n i t).1) ε (markTime v ε (hub n i t)) =
      arc v (hub n i t) ε (marker v ε (hub n i t)) := by
    let p := hub n i t
    change arc v (hub n p.1 (markTime v ε p)) ε (offset n (markTime v ε p)) = _
    rw [hs.1,hs.2]
  exact (q.embedded _ _ _ _ (he.trans hm.symm)).2

end LeanK6.Divisibility.Regularization
