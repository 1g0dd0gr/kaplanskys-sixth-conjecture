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
public import LeanK6.SphereIntegrality.ComplexAnalysis.PowerCover

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Set Metric Complex
open scoped Classical
namespace ComplexAnalysis
variable {ι : Type} [Fintype ι] {d : ι → ℂ → ℂ} {c : ι → ℝ → ℝ} {u : ℂ}

theorem positive_axis : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [ofReal_zero] using
      (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact eventually_mem_nhdsWithin.mono fun _ t => ofReal_ne_zero.mpr (ne_of_gt t)

theorem tilt_unit {J : Type} [Finite J] (g : J → ℂ) (k : ∀ j, g j ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, (u*g j).re ≠ 0 := by
  obtain ⟨a,p⟩ := (finite_range (fun j => (g j).re / (g j).im)).exists_notMem
  let v := 1+(a:ℂ)*I
  have t : v.re = 1 := by simp [v]
  have m : v.im = a := by simp [v]
  have v0 : v ≠ 0 := fun h => one_ne_zero (t.symm.trans (by rw [h,zero_re]))
  refine ⟨v/↑‖v‖,by rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr v0)],?_⟩
  intro j e
  rw [div_mul_eq_mul_div,div_ofReal_re,div_eq_zero_iff,mul_re,t,m,one_mul,sub_eq_zero] at e
  rcases e with e|e
  · by_cases d : (g j).im = 0
    · exact k j (Complex.ext (by rw [e,d,mul_zero,zero_re]) d)
    exact p ⟨j,(div_eq_iff d).mpr e⟩
  exact (norm_ne_zero_iff.mpr v0) e

theorem initial {f : ℂ → ℂ} (k : Hol f 0) (m : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ u : ℂ, (u*a).re ≠ 0 →
      ∀ᶠ y : ℝ in 𝓝[>] 0, (u*f y).re ≠ 0 := by
  obtain ⟨n,g,h,b,e⟩ := k.analytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (fun v => (m.and (v.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ l => l.1 l.2)
  refine ⟨_,b,fun u d => ?_⟩
  have t : ∀ᶠ z in 𝓝 (0:ℂ), (u*g z).re ≠ 0 :=
    ((continuousAt_const.mul h.continuousAt).re).eventually_ne d
  filter_upwards [positive_axis.eventually ((e.and t).filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with y a r
  rw [a.1,sub_zero,smul_eq_mul,mul_left_comm,← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt r)) a.2

def positions (u : ℂ) (d : ι → ℂ → ℂ) (i : ι) (s : ℝ) := (u*d i s).re

theorem direction_free (k : ∀ i, Hol (d i) 0)
    (l : ∀ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (fun i => d i z)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, Function.Injective (fun i => positions u d i s) := by
  let J := {p : ι × ι // p.1 ≠ p.2}
  choose g a p using fun j : J => initial ((k j.val.1).sub (k j.val.2))
    (l.mono fun _ t => sub_ne_zero.mpr (t.ne j.property))
  obtain ⟨u,b,h⟩ := tilt_unit g a
  refine ⟨u,b,?_⟩
  filter_upwards [eventually_all.mpr (fun j => p j u (h j))] with s v i j e
  by_contra n
  apply v ⟨(i,j),n⟩
  rw [mul_sub,sub_re,sub_eq_zero]
  exact e

theorem positions_near (k : ∀ i, Hol (d i) 0) (m : ∀ i, d i 0 = 0) (u : ℂ) :
    (∀ i, positions u d i 0 = 0) ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, ContinuousAt (positions u d i) s := by
  refine ⟨by simp [positions,m],eventually_all.mpr fun i => ?_⟩
  have p := continuous_ofReal.tendsto 0
  rw [ofReal_zero] at p
  exact (p.eventually (k i).near).mono fun _ t =>
    (continuousAt_const.mul (t.cont.comp continuous_ofReal.continuousAt)).re

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
