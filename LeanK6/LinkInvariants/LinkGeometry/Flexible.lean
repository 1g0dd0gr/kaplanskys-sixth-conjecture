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

public import LeanK6.LinkInvariants.LinkGeometry.Average

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable [TopologicalSpace I] {N : I → C1Link C E3} {W : I → C → ℝ → E3} {R : I → ℝ}

structure Flexible (N : I → C1Link C E3) (W : I → C → ℝ → E3) : Prop where
  vary : Vary N
  field : ∀ c, Continuous (fun p : I × ℝ => W p.1 c p.2)
  periodic : ∀ i c, Periodic (W i c) 1
  transverse : ∀ i c t, LinearIndependent ℝ ![deriv ((N i).curve c) t,W i c t]

namespace Flexible

variable (h : Flexible N W)

include h

theorem smooth_family (p : Continuous R) (c : C) :
    Continuous (fun v : ℝ × I × ℝ => avg (W v.2.1 c) (v.1*R v.2.1) v.2.2) := by
  have m := continuous_avg (F:=fun v : ℝ × I => W v.2 c)
    ((h.field c).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (continuous_fst.mul (p.comp continuous_snd))
  exact m.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

variable [CompactSpace I] [Finite C]

theorem admissible (p : Continuous R) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ i c t,
      LinearIndependent ℝ ![deriv ((N i).curve c) t,avg (W i c) (r*R i) t] := by
  have b : ∀ᶠ r in 𝓝 (0:ℝ), ∀ c, ∀ y ∈ univ ×ˢ Icc (0:ℝ) 1,
      LinearIndependent ℝ ![deriv ((N y.1).curve c) y.2,avg (W y.1 c) (r*R y.1) y.2] := by
    refine eventually_all.mpr fun c => ?_
    apply compact_uniform (isCompact_univ.prod isCompact_Icc)
    intro y _
    rw [← nhds_prod_eq]
    have u := (h.smooth_family p c).tendsto (0,y)
    simp only [zero_mul,avg_zero] at u
    exact transverse_eventually (h.transverse _ _ _) (((h.vary.tangent c).comp
      continuous_snd).tendsto (0,y)) u
  filter_upwards [b] with r g i c t
  have m := g c (i,Int.fract t) ⟨trivial,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  simp only [periodic_fract (periodic_derivative ((N i).periodic c)),
    periodic_fract (periodic_avg (h.periodic i c) _)] at m
  exact m

theorem smooth (p : Continuous R) (u : ∀ i, R i = 0 → ∀ c, ContDiff ℝ 1 (W i c)) :
    ∃ H : ∀ i, LinkApprox.Framing (N i), FieldVaries H ∧
      ∀ i, R i = 0 → ∀ c t, (H i).vector c t = W i c t := by
  obtain ⟨r,q,e⟩ := (((h.admissible p).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0))).exists
  have v (i : I) (c : C) : ContDiff ℝ 1 (avg (W i c) (r*R i)) := by
    by_cases a : R i = 0
    · rw [a,mul_zero,show avg (W i c) 0 = W i c from funext (avg_zero _)]
      exact u i a c
    exact avg_smooth ((h.field c).comp (continuous_const.prodMk continuous_id))
      (mul_ne_zero (ne_of_gt e) a)
  refine ⟨fun i => ⟨fun c => avg (W i c) (r*R i),
    fun c => periodic_avg (h.periodic i c) _,v i,q i⟩, ?_,?_⟩
  · exact fun c => (h.smooth_family p c).comp (continuous_const.prodMk continuous_id)
  exact fun i a c t => by simp only [a,mul_zero,avg_zero]

end Flexible

end LeanK6.Divisibility.Geometry
end

