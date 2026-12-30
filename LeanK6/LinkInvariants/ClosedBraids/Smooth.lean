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
public import LeanK6.LinkInvariants.ClosedBraids.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open Set Function Filter Topology
open scoped unitInterval ContDiff

variable {g : Perm m}

def clip : ℝ → I := projIcc 0 1 zero_le_one

theorem clip_le {t : ℝ} (h : t ≤ 0) : clip t = 0 := projIcc_of_le_left _ h

theorem clip_ge {t : ℝ} (h : 1 ≤ t) : clip t = 1 := projIcc_of_right_le _ h

theorem clip_mid {t : ℝ} (h : t ∈ unitInterval) : (clip t).val = t :=
  congrArg Subtype.val (projIcc_of_mem _ h)

theorem progress_clip (b : Bool) (t : ℝ) :
    progress b (clip t) = ease (if b then 2*t-1 else 2*t) := by
  unfold progress
  rcases lt_or_ge t 0 with hl | hl
  · rw [clip_le hl.le]
    change ease (if b then 2*0-1 else 2*0) = _
    rw [ease_before (by split <;> norm_num), ease_before (by split <;> linarith)]
  rcases le_or_gt t 1 with hr | hr
  · rw [clip_mid ⟨hl, hr⟩]
  · rw [clip_ge hr.le]
    change ease (if b then 2*1-1 else 2*1) = _
    rw [ease_after (by split <;> norm_num), ease_after (by split <;> linarith)]

def expand (b : I → Conf m) (i : Fin m) (t : ℝ) : ℂ := (b (clip t)).val i

def Smooth (b : I → Conf m) : Prop := ∀ i, ContDiff ℝ ∞ (expand b i)

@[local fun_prop] theorem smooth_ofReal {k : ℕ∞ω} : ContDiff ℝ k Complex.ofReal :=
  Complex.ofRealCLM.contDiff

@[local fun_prop] theorem smooth_re {k : ℕ∞ω} : ContDiff ℝ k Complex.re :=
  Complex.reCLM.contDiff

@[local fun_prop] theorem smooth_im {k : ℕ∞ω} : ContDiff ℝ k Complex.im :=
  Complex.imCLM.contDiff

theorem smooth_letter (a : Letter m) : Smooth a.travel := by
  intro i
  have h : expand a.travel i = fun t =>
      (mix (progress a.over (clip t)) i (a.edge.s i) : ℂ) +
      mix (progress (!a.over) (clip t)) i (a.edge.s i) * Complex.I := by
    funext t
    have ⟨hx, hz⟩ := a.coordinates (clip t) i
    rw [← hx, ← hz]
    exact (Complex.re_add_im _).symm
  rw [h]
  simp_rw [progress_clip]
  unfold mix
  cases h : a.over <;> simp <;> fun_prop

theorem half_clip_left {t : ℝ} (h : t ≤ 1/2) : clip t = half 0 (clip (2*t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [clip_le ht, clip_le (by linarith)]
    exact Subtype.ext (by simp [half])
  apply Subtype.ext
  change (clip t).val = ((clip (2*t)).val + 0)/2
  rw [clip_mid ⟨ht.le, by linarith⟩, clip_mid ⟨by linarith, by linarith⟩]
  ring

theorem half_clip_right {t : ℝ} (h : 1/2 ≤ t) : clip t = half 1 (clip (2*t-1)) := by
  rcases le_or_gt 1 t with ht | ht
  · rw [clip_ge ht, clip_ge (by linarith)]
    exact Subtype.ext (by norm_num [half])
  apply Subtype.ext
  change (clip t).val = ((clip (2*t-1)).val + 1)/2
  rw [clip_mid ⟨by linarith, ht.le⟩, clip_mid ⟨by linarith, by linarith⟩]
  ring

theorem expand_cons (a : Letter m) (w : List (Letter m)) (i : Fin m) (t : ℝ) :
    expand (scan (a :: w)) i t =
      expand a.travel i (2*t) + expand (scan w) (a.edge.s i) (2*t-1) -
        (origin m).val (a.edge.s i) := by
  unfold expand
  rcases le_total t (1/2) with h | h
  · rw [half_clip_left h, half_left, scan_head, clip_le (by linarith : 2*t - 1 ≤ 0),
      Path.source, add_sub_cancel_right]
  · rw [half_clip_right h, half_right, scan_tail, clip_ge (by linarith : 1 ≤ 2*t),
      Path.target]
    change _ = (origin m).val (a.edge.s i) + _ - _
    rw [add_sub_cancel_left]
    rfl

theorem smooth_scan (w : List (Letter m)) : Smooth (scan w) := by
  induction w with
  | nil => exact fun i => contDiff_const
  | cons a w ih =>
    intro i
    rw [show expand (scan (a :: w)) i = _ from funext (expand_cons a w i)]
    refine (((smooth_letter a i).comp ?_).add ((ih _).comp ?_)).sub contDiff_const <;>
      fun_prop

theorem expand_at (b : Travel g) (i : Fin m) (s : ℝ) (k : ℤ)
    (hs : (k : ℝ) ≤ s) (ht : s ≤ k + 1) :
    expand b ((g ^ k) i) (s-k) = unroll b i s := by
  let t := clip (s-k)
  have h : t.val = s-k := clip_mid ⟨by linarith, by linarith⟩
  have e := unroll_add b i t.val k
  rw [show t.val + k = s by linarith, unroll_unit] at e
  exact e.symm

theorem unroll_near (b : Travel g) (i : Fin m) (s : ℝ) (k : ℤ)
    (hs : (k : ℝ) - 1 < s) (ht : s < k + 1) :
    unroll b i s =
      expand b ((g ^ (k - 1)) i) (s - (k - 1 : ℤ)) +
      expand b ((g ^ k) i) (s-k) - (origin m).val ((g ^ k) i) := by
  rcases le_total s (k : ℝ) with h | h
  · rw [expand_at b _ _ _ (by push_cast; linarith) (by push_cast; linarith),
        expand, clip_le (by linarith), Path.source, add_sub_cancel_right]
  · rw [expand_at b _ _ k h ht.le, expand, clip_ge (by push_cast; linarith), Path.target]
    have e : g ((g ^ (k - 1)) i) = (g ^ k) i := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    change _ = (origin m).val (g _) + _ - _
    rw [e, add_sub_cancel_left]

theorem smooth_unroll {b : Travel g} (hb : Smooth b) (i : Fin m) :
    ContDiff ℝ ∞ (unroll b i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let k := ⌊t⌋
  have he : unroll b i =ᶠ[𝓝 t] (fun s =>
      expand b ((g ^ (k - 1)) i) (s - (k - 1 : ℤ)) +
      expand b ((g ^ k) i) (s-k) - (origin m).val ((g ^ k) i)) := by
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 < t by
      dsimp [k]; linarith [Int.floor_le t]) (Int.lt_floor_add_one t)] with s hs
    exact unroll_near b i s k hs.1 hs.2
  refine ContDiffAt.congr_of_eventuallyEq (ContDiff.contDiffAt ?_) he
  exact (((hb _).comp (contDiff_id.sub contDiff_const)).add
    ((hb _).comp (contDiff_id.sub contDiff_const))).sub contDiff_const

end LeanK6.Divisibility.SpatialBraid
end

