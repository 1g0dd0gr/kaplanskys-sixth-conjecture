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

public import LeanK6.LinkInvariants.Annulus.Quarters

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

attribute [local fun_prop] smooth_re smooth_im

theorem joint_wave (hb : Smooth b) (i : Fin m) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => wave b z.1 i z.2) := by
  have hu := smooth_unroll hb i
  apply contDiff_euclidean.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => wave b z.1 i z.2 0)
    simp_rw [wave_x,rad]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => wave b z.1 i z.2 1)
    simp_rw [wave_y,rad]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => wave b z.1 i z.2 2)
    simp_rw [wave_z]
    fun_prop

theorem eventual_rise (hb : Smooth b) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (i : Fin m) (s : ℝ), s ∈ Icc 0 (1/8) →
       0 < deriv (wave b ε i) s 1 := by
  refine eventually_all.mpr fun i => compact_uniform isCompact_Icc fun t ht => ?_
  have h : Continuous (fun z : ℝ × ℝ => deriv (wave b z.1 i) z.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
      (parametric (f := fun ε => wave b ε i) (joint_wave hb i))
  rw [← nhds_prod_eq]
  refine (h.tendsto (0,t)).eventually (lt_mem_nhds ?_)
  change 0 < deriv (wave b 0 i) t 1
  have c : 0 < Real.cos (2*π*t) := cosine_pos (by constructor <;> linarith [ht.1, ht.2])
  rw [dy hb,show rad b 0 i = fun _ => 1 by funext x; simp [rad],deriv_const']
  simp only [zero_mul,zero_add,one_mul]
  positivity

theorem join_mono {f : ℝ → ℝ} (l : StrictMonoOn f (Icc s t)) (r : StrictMonoOn f (Icc t u)) :
    StrictMonoOn f (Icc s u) := by
  intro x hx y hy e
  rcases le_or_gt y t with h | h
  · exact l ⟨hx.1,e.le.trans h⟩ ⟨hx.1.trans e.le,h⟩ e
  rcases le_or_gt t x with p | p
  · exact r ⟨p,hx.2⟩ ⟨p.trans e.le,hy.2⟩ e
  exact (l ⟨hx.1,p.le⟩ ⟨hx.1.trans p.le,le_rfl⟩ p).trans
    (r ⟨le_rfl,h.le.trans hy.2⟩ ⟨h.le,hy.2⟩ h)

theorem climb (hb : Smooth b) (i : Fin m)
    (h : ∀ s ∈ Icc 0 (1/8), 0 < deriv (wave (quick b) ε i) s 1) :
    StrictMonoOn (fun s => wave (quick b) ε i s 1) band := by
  refine join_mono (t := 0) ?_ (join_mono (t := 1/8) ?_ ?_)
  · intro x hx y hy e
    dsimp only
    rw [wave_y, wave_y,rad_before b ε i hx, rad_before b ε i hy]
    exact mul_lt_mul_of_pos_left (sine_mono ⟨hx.1,by linarith [hx.2]⟩
      ⟨hy.1,by linarith [hy.2]⟩ e) (Real.exp_pos _)
  · have u := smooth_wave (smooth_quick hb) ε i
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp u.continuous).continuousOn
    intro t ht
    exact (h _ (interior_subset ht)).trans_eq
      (coordinate (u.differentiable (by simp)) t 1).deriv.symm
  · intro x hx y hy e
    dsimp only
    rw [wave_y, wave_y,rad_after b ε i ⟨hx.1,by linarith [hx.2]⟩,
      rad_after b ε i ⟨hy.1,by linarith [hy.2]⟩]
    exact mul_lt_mul_of_pos_left (sine_mono ⟨by linarith [hx.1],hx.2⟩
      ⟨by linarith [hy.1],hy.2⟩ e) (Real.exp_pos _)

end LeanK6.Divisibility.Annulus
end

