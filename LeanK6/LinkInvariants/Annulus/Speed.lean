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

public import LeanK6.LinkInvariants.ElementaryTangles.Vertical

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

def fast (b : Travel g) (a : ℝ) (h : 1 ≤ a) : Travel g :=
  b.reparam (fun t => clip (a*t.val))
    (by unfold clip; fun_prop)
    (clip_le (show a*0 ≤ 0 by simp)) (clip_ge (show 1 ≤ a*1 by simpa))

theorem expand_fast (b : Travel g) (h : 1 ≤ a) (i : Fin m) (t : ℝ) :
    expand (fast b a h) i t = expand b i (a*t) := by
  change (b (clip (a*(clip t).val))).val i = (b (clip (a*t))).val i
  rcases le_or_gt t 0 with hl | hl
  · rw [clip_le hl,clip_le (show a * (↑(0 : unitInterval) : ℝ) ≤ 0 by simp),
      clip_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl)]
  rcases le_or_gt 1 t with hr | hr
  · rw [clip_ge hr,clip_ge (show 1 ≤ a * (↑(1 : unitInterval) : ℝ) by simpa),
      clip_ge (one_le_mul_of_one_le_of_one_le h hr)]
  rw [clip_mid ⟨hl.le,hr.le⟩]

theorem smooth_fast (hb : Smooth b) (h : 1 ≤ a) : Smooth (fast b a h) := by
  intro i
  rw [show expand (fast b a h) i = _ from funext (expand_fast b h i)]
  exact (hb i).comp (contDiff_const.mul contDiff_id)

def rate (u : ℝ) := 1 + 7 * u^2

theorem rate_ge (u : ℝ) : 1 ≤ rate u := by unfold rate; nlinarith [sq_nonneg u]

def sped (b : Travel g) (u : ℝ) : Travel g := fast b (rate u) (rate_ge u)

theorem sped_zero (b : Travel g) : sped b 0 = b := by
  ext t : 2
  change b (clip (rate 0 * t.val)) = b t
  simp only [rate, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, one_mul]
  exact congrArg b (Subtype.ext (clip_mid t.property))

theorem smooth_sped (hb : Smooth b) (i : Fin m) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => unroll (sped b z.1) i z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let k := ⌊z.2⌋
  let A (j : ℤ) (x : ℝ × ℝ) := expand b ((g ^ j) i) (rate x.1 * (x.2-j))
  have a (j : ℤ) : ContDiff ℝ ∞ (A j) :=
    (hb _).comp (f := fun x : ℝ × ℝ => rate x.1 * (x.2-j)) (by unfold rate; fun_prop)
  refine ContDiffAt.congr_of_eventuallyEq (((a (k-1)).add (a k)).sub
    (contDiff_const (c := (origin m).val ((g^k) i)))).contDiffAt ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (show (k : ℝ) - 1 < z.2 by
      dsimp [k]; linarith [Int.floor_le z.2]) (Int.lt_floor_add_one z.2))] with x hx
  rw [unroll_near (sped b x.1) i x.2 k hx.1 hx.2]
  simp only [sped,expand_fast,A]

end LeanK6.Divisibility.Annulus
end

