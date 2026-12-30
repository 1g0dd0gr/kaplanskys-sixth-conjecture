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

public import LeanK6.LinkInvariants.RadialProjection.Gap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

structure Meet (P : Leg m → ℝ → E3) (A B : Leg m) (y : ℝ) : Prop where
  first : Zone P A y
  second : Zone P B y
  tie : atY P A y 0 = atY P B y 0

theorem Meet.symm (h : Meet P A B y) : Meet P B A y := ⟨h.second,h.first,h.tie.symm⟩

theorem Meet.zero (h : Meet P A B y) : gap P A B y = 0 := sub_eq_zero.mpr h.tie

structure Switch (P : Leg m → ℝ → E3) (A B : Leg m) (y : ℝ) : Prop extends Meet P A B y where
  order : ∀ᶠ t in 𝓝[>] y, atY P B t 0 < atY P A t 0

theorem Span.switch (h : Span P A B a d) (hy : y ∈ Ioo a d) (r : gap P A B y = 0) :
    Switch P A B y := by
  obtain ⟨u,v⟩ := h.active y hy
  refine ⟨⟨u,v,sub_eq_zero.mp r⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)] with z p q
  exact sub_pos.mp (r.symm.trans_lt (h.mono hy q p))

theorem Span.unique (h : Span P A B a d) (hy : y ∈ Ioo a d) (hz : z ∈ Ioo a d)
    (p : Meet P A B y) (q : Meet P A B z) : y = z :=
  h.mono.injOn hy hz (p.zero.trans q.zero.symm)

theorem roots_near (h : Follows l F P) (hs : ∀ᶠ i in l, Span (F i) A B a d)
    (u : Span P A B s t) (v : Meet P A B y) (p : y ∈ Ioo s t)
    {c w : ℝ} (hc : y ∈ Ioo c w) (hd : Ioo c w ⊆ Ioo a d) :
    ∀ᶠ i in l, ∃ x ∈ Ioo c w, gap (F i) A B x = 0 := by
  obtain ⟨r,r₀,r₁⟩ := exists_between (max_lt p.1 hc.1)
  obtain ⟨z,z₀,z₁⟩ := exists_between (lt_min p.2 hc.2)
  have rr : r ∈ Ioo s t := ⟨(max_lt_iff.mp r₀).1,r₁.trans p.2⟩
  have zz : z ∈ Ioo s t := ⟨p.1.trans z₀,(lt_min_iff.mp z₁).1⟩
  have rg := (gap_limit h (u.active r rr).1 (u.active r rr).2).eventually
    (gt_mem_nhds ((u.mono rr p r₁).trans_eq v.zero))
  have zg := (gap_limit h (u.active z zz).1 (u.active z zz).2).eventually
    (lt_mem_nhds (v.zero.symm.trans_lt (u.mono p zz z₀)))
  have within : Icc r z ⊆ Ioo c w := Icc_subset_Ioo (max_lt_iff.mp r₀).2 (lt_min_iff.mp z₁).2
  filter_upwards [rg,zg,hs,h.approx] with i l n s k
  have m : ContinuousOn (gap (F i) A B) (Icc r z) := by
    intro t ht
    obtain ⟨l,w⟩ := s.active _ (hd (within ht))
    exact (gap_cont k l w).continuousWithinAt
  obtain ⟨x,xp,xg⟩ := intermediate_value_Icc (r₁.trans z₀).le m (show 0 ∈ Icc _ _ from
    ⟨le_of_lt l,le_of_lt n⟩)
  exact ⟨x,within xp,xg⟩

theorem moving_root (h : Follows l F P) (hs : ∀ᶠ i in l, Span (F i) A B a d)
    (u : Span P A B s t) (v : Meet P A B y) (p : y ∈ Ioo s t) (q : y ∈ Ioo a d) :
    ∃ R : I → ℝ, Tendsto R l (𝓝 y) ∧
      ∀ᶠ i in l, R i ∈ Ioo a d ∧ Switch (F i) A B (R i) := by
  let R (i : I) := invFunOn (gap (F i) A B) (Ioo a d) 0
  refine ⟨R,?_,?_⟩
  · apply tendsto_def.mpr
    intro W w
    obtain ⟨c,w',c₁,c₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem w (isOpen_Ioo.mem_nhds q))
    have a₁ : Ioo c w' ⊆ Ioo a d := fun _ h => (c₂ h).2
    filter_upwards [hs,roots_near h hs u v p c₁ a₁] with i hi hx
    obtain ⟨x,hx,ex⟩ := hx
    have e : R i = x := by
      unfold R
      rw [← ex, hi.mono.injOn.leftInvOn_invFunOn (a₁ hx)]
    exact show R i ∈ W from e.symm ▸ (c₂ hx).1
  · filter_upwards [hs,roots_near h hs u v p q Subset.rfl] with i hi hx
    have z := invFunOn_pos hx
    exact ⟨z.1,hi.switch z.1 z.2⟩

end LeanK6.Divisibility.Radial
end

