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

public import LeanK6.LinkInvariants.Annulus.Velocity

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

def width (ε u : ℝ) := ε + (1-ε)*(1-u)^2

theorem width_pos (h : 0 < ε) (k : ε ≤ 1) (u : ℝ) : 0 < width ε u :=
  add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr k) (sq_nonneg _))

theorem parametric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (h : ContDiff ℝ ∞ (fun y : ℝ × ℝ => f y.1 y.2)) :
    Continuous (fun y : ℝ × ℝ => deriv (f y.1) y.2) := by
  refine ((h.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := ((0,1) : ℝ × ℝ)))).congr (fun z => ?_)
  have u := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact (HasFDerivAt.comp_hasDerivAt z.2
    ((h.differentiable (by simp) z).hasFDerivAt) u).deriv.symm

def deformation (b : Travel g) (ε u : ℝ) : Component g → ℝ → E3 :=
  orbit (sped b u) (width ε u)

theorem smooth_deformation (hb : Smooth b) (ε : ℝ) (c : Component g) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deformation b ε z.1 c z.2) := by
  have hu : ContDiff ℝ ∞ (fun z : ℝ × ℝ => unroll (sped b z.1) c.out (turns c*z.2)) :=
    (smooth_sped hb c.out).comp (f := fun z : ℝ × ℝ => (z.1,(turns c : ℝ)*z.2)) (by fun_prop)
  apply contDiff_euclidean.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => deformation b ε z.1 c z.2 0)
    simp_rw [deformation,orbit,wave_x,rad,width]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => deformation b ε z.1 c z.2 1)
    simp_rw [deformation,orbit,wave_y,rad,width]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => deformation b ε z.1 c z.2 2)
    simp_rw [deformation,orbit,wave_z]
    fun_prop

theorem compression_family (hb : Smooth b) (h : 0 < ε) (k : ε ≤ 1) :
    Family (deformation b ε) (fun _ _ _ => vertical) := by
  exact Family.of_deriv (fun _ => periodic_orbit _ _) (fun _ _ _ => rfl)
    (fun u => embedded_orbit _ (width_pos h k u))
    (fun c => (smooth_deformation hb ε c).continuous)
    (fun _ => continuous_const)
    (fun u c => (smooth_orbit (smooth_fast hb (rate_ge u)) _ c).differentiable (by simp))
    (fun c => parametric (f := fun u => deformation b ε u c) (smooth_deformation hb ε c))
    (fun u c t => vertical_transverse (nonvertical_orbit (smooth_fast hb (rate_ge u)) _ c t))

def quick (b : Travel g) : Travel g := fast b 8 (by norm_num)

theorem compressed (hb : Smooth b) (h : 0 < ε) (k : ε ≤ 1) (col : Component g → D)
    (d : FramedLink D) :
    Calculates (circuit b) (fun _ _ => vertical) col d ↔
    Calculates (orbit (quick b) ε) (fun _ _ => vertical) col d := by
  have h0 : deformation b ε 0 = circuit b := by
    rw [deformation,sped_zero,show width ε 0 = 1 by unfold width; ring,orbit_one]
  have h1 : deformation b ε 1 = orbit (quick b) ε := by
    have e : sped b 1 = quick b := by
      unfold sped fast quick
      congr 1
      norm_num [rate]
    rw [deformation,e,show width ε 1 = ε by unfold width; ring]
  simpa only [h0,h1] using (compression_family hb h k).equivalent 0 1 col d

end LeanK6.Divisibility.Annulus
end

