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

public import LeanK6.Rigidity.AnnularTwists.Secant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open Centered

namespace Fixed

variable {U : Set TwoSphere} {G : ℂ → ℂ} {m : ℕ} {x : Ordered m}

theorem secants (f : Fixed U G) (c : Clear U x) :
    ∃ L : PlaneFamily I, (∀ t, t = 0 ∨ t = 1 → ∀ z, L.move t z = f.regular.alexander.move t z) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ i, (↑(center x i + d) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) ∧
        ∀ t, L.move t (center x i + d) - L.move t (center x i) = f.angle x t i * d := by
  obtain ⟨L,hL,near⟩ := Centered.prescribe x (F:=f.regular.alexander)
    (f.locally_centered c) (fun _ _ => 0) (fun _ => continuous_const) (fun _ => rfl)
    (fun i => ⟨1,f.end_germ c i⟩)
  let P (t : I) (d : ℂ) := ∀ i,
    (↑(center x i + d) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) ∧
      L.move t (center x i + d) = f.regular.alexander.move t (center x i) + f.angle x t i * d
  have h (s : I) : ∀ᶠ q : I × ℂ in 𝓝 (s,0), P q.1 q.2 := by
    apply Filter.eventually_all.mpr
    intro i
    have ct : Continuous (fun q : I × ℂ => (↑(center x i + q.2) : TwoSphere)) :=
      OnePoint.continuous_coe.comp (continuous_const.add continuous_snd)
    have hm : (↑(center x i + (0:ℂ)) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) := by
      rw [add_zero]
      exact mem_connectedComponentIn (c.mem i)
    refine Filter.Eventually.and ((open_component c.openSet _).preimage ct |>.mem_nhds hm) ?_
    filter_upwards [near i s] with q hq
    rw [fractional,zero_mul,add_zero,div_one] at hq
    exact hq
  obtain ⟨d,hd,g⟩ := uniform_germ (P:=P) h
  have h₀ : ‖(0:ℂ) - 0‖ ≤ d := by rw [sub_zero,norm_zero]; exact hd.le
  have h₁ : ‖(d : ℂ) - 0‖ ≤ d := by rw [sub_zero,Complex.norm_real,Real.norm_of_nonneg hd.le]
  refine ⟨L,hL,d,hd,fun i => ⟨(g 0 _ h₁ i).1,fun t => ?_⟩⟩
  have base := (g t 0 h₀ i).2
  rw [add_zero,mul_zero,add_zero] at base
  rw [(g t _ h₁ i).2,base,add_sub_cancel_left]

theorem trail_secants (f : Fixed U G) (c : Clear U x) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, (↑(center x i + d) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) ∧
      Index.ind (fun t => ((f.trail c t).2 i).val) =
        Secant.winding f.regular.alexander (center x i + d) (center x i) := by
  obtain ⟨L,e,d,hd,H⟩ := f.secants c
  refine ⟨d,hd,fun i => ⟨(H i).1,?_⟩⟩
  have nd := Complex.ofReal_ne_zero.mpr hd.ne'
  have hn : center x i + d ≠ center x i := fun h => nd (add_left_cancel (h.trans (add_zero _).symm))
  have good : Index.Good (fun t => ((f.trail c t).2 i).val) :=
    ⟨(continuous_tangent i).comp (f.trail c).continuous,fun t => tangent_ne _ _⟩
  have loop : ((f.trail c 0).2 i).val = ((f.trail c 1).2 i).val := by
    rw [(f.trail c).source,(f.trail c).target]
  rw [← Secant.same_ends L _ e hn,← Index.scale (div_ne_zero nd (tangent_ne x i)) good loop,
    Secant.winding]
  apply congrArg Index.ind
  funext t
  rw [(H i).2 t,← f.step c t i]
  change (d : ℂ) / tangent x i * tangent (f.trail c t) i = _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]

end Fixed

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
