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

public import LeanK6.Rigidity.TangentDirections.FlowSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open Metric

theorem slope_pos {f : ℝ → ℝ} {a v : ℝ} (h : HasDerivAt f v a) (hv : 0 < v) :
    ∃ r > 0, ∀ b, |b-a| < r → (a < b → f a < f b) ∧ (b < a → f b < f a) := by
  have e : ∀ᶠ b in 𝓝[≠] a, 0 < slope f a b :=
    (hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hv)
  obtain ⟨r,hr,k⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp e)
  refine ⟨r,hr,fun b hb => ?_⟩
  have t := k (show dist b a < r by rwa [Real.dist_eq])
  rw [slope_def_field] at t
  constructor
  · intro l
    exact sub_pos.mp ((lt_div_iff₀ (sub_pos.mpr l)).mp (t l.ne') |>.trans_eq' (zero_mul _))
  intro l
  exact sub_neg.mp ((div_pos_iff.mp (t l.ne)).resolve_left
    (fun g => (sub_neg.mpr l).not_ge g.2.le)).1

namespace Orbit

variable {L : ℂ → ℂ} {γ : ℝ → ℂ} {p : ℂ} {r a b : ℝ}

theorem crossing_unique (h : Orbit L γ) (k : CrossSection L p r) (hab : a < b)
    (ha : γ a ∈ slice L p r) (hb : γ b ∈ slice L p r) : False := by
  obtain ⟨d,hd,m⟩ := slope_pos ((normal (L p)).hasFDerivAt.comp_hasDerivAt a (h.speed a))
    (normal_pos (k.near _ ha.1))
  have away : ∀ c, a < c → γ c ∈ slice L p r → a+d ≤ c := by
    intro c l hc
    by_contra! e
    have t : normal (L p) (γ a) < normal (L p) (γ c) :=
      (m c (by rw [abs_of_pos (sub_pos.mpr l)]; linarith)).1 l
    exact t.ne ((show normal (L p) (γ a) = normal (L p) p from ha.2).trans
      (show normal (L p) (γ c) = normal (L p) p from hc.2).symm)
  obtain ⟨x,⟨hx,hy⟩,hmin⟩ := ((isCompact_Icc (a := a+d) (b := b)).inter_right
    ((slice_closed L p r).preimage h.continuous)).exists_isMinOn
      ⟨b,⟨away b hab hb,le_rfl⟩,hb⟩ continuousOn_id
  obtain ⟨c,hc,hg⟩ := h.middle k (lt_of_lt_of_le (lt_add_of_pos_right a hd) hx.1) ha hy
  exact hc.2.not_ge (hmin (show c ∈ Icc (a+d) b ∩ γ ⁻¹' slice L p r from
    ⟨⟨away c hc.1 hg,hc.2.le.trans hx.2⟩,hg⟩))

end Orbit

structure Motion (L : ℂ → ℂ) (Φ : ℝ × ℂ → ℂ) : Prop where
  continuous : Continuous Φ
  zero : ∀ z, Φ (0,z) = z
  speed : ∀ z, HasDerivAt (fun s => Φ (s,z)) (Complex.exp (L z)) 0

namespace Motion

variable {L : ℂ → ℂ} {Φ : ℝ × ℂ → ℂ} {p : ℂ} {r : ℝ}

theorem crossing (m : Motion L Φ) (k : CrossSection L p r) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 p, ∃ t ∈ Icc (-ε) ε, Φ (t,z) ∈ slice L p r := by
  let A := normal (L p)
  obtain ⟨d,hd,e⟩ := slope_pos (A.hasFDerivAt.comp_hasDerivAt 0 (m.speed p))
    (normal_pos (by simp [Real.pi_pos]))
  have h : ∀ᶠ q : ℝ × ℂ in 𝓝 (0,p), Φ q ∈ closedBall p r :=
    m.continuous.continuousAt.preimage_mem_nhds (by rw [m.zero]; exact closedBall_mem_nhds _ k.pos)
  obtain ⟨D,hD,V,hV,g⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ,hδ,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  obtain ⟨ε,hε,u⟩ := exists_between (lt_min hd hδ)
  obtain ⟨hl,hr⟩ := lt_min_iff.mp u
  have lo : A (Φ (-ε,p)) < A (Φ (0,p)) :=
    (e (-ε) (by simpa [abs_of_pos hε])).2 (neg_neg_of_pos hε)
  have hi : A (Φ (0,p)) < A (Φ (ε,p)) := (e ε (by simpa [abs_of_pos hε])).1 hε
  rw [m.zero] at lo hi
  have c (s : ℝ) : Continuous (fun z => A (Φ (s,z))) :=
    A.continuous.comp (m.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hV, (c (-ε)).continuousAt.eventually (gt_mem_nhds lo),
    (c ε).continuousAt.eventually (lt_mem_nhds hi)] with z hz h₁ h₂
  have a : Continuous (fun t => A (Φ (t,z))) :=
    A.continuous.comp (m.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (neg_le_self hε.le) a.continuousOn
    (show A p ∈ Icc (A (Φ (-ε,z))) (A (Φ (ε,z))) from ⟨h₁.le,h₂.le⟩)
  refine ⟨s,hs,g (show (s,z) ∈ D ×ˢ V from ⟨j ?_,hz⟩),eq⟩
  simpa [mem_closedBall,Real.dist_eq] using (abs_le.mpr hs).trans hr.le

end Motion

theorem Orbit.escape {L : ℂ → ℂ} {γ : ℝ → ℂ} {Φ : ℝ × ℂ → ℂ}
    (h : Orbit L γ) (m : Motion L Φ) (ht : ∀ a s, Φ (s,γ a) = γ (a+s))
    {K : Set ℂ} (hk : IsCompact K) : ∃ s ≥ 0, γ s ∉ K := by
  by_contra! hb
  obtain ⟨p,_,n,hn,lim⟩ := hk.tendsto_subseq
    (x := fun l : ℕ => γ l) (fun l => hb l (Nat.cast_nonneg _))
  obtain ⟨r,k⟩ := local_section h.field p
  obtain ⟨ε,hε,e⟩ := m.crossing k
  have unbounded (B : ℝ) : ∃ a > B, γ a ∈ slice L p r := by
    have l : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop
    obtain ⟨j,⟨s,hs,t⟩,hl⟩ := ((lim.eventually e).and (l.eventually (eventually_gt_atTop
      (B+ε)))).exists
    refine ⟨n j + s,?_,(ht (n j) s) ▸ t⟩
    change B+ε < n j at hl
    linarith [hs.1]
  obtain ⟨a,_,ha⟩ := unbounded 0
  obtain ⟨b,hab,hb'⟩ := unbounded a
  exact h.crossing_unique k hab ha hb'

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
