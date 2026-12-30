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
public import LeanK6.SphereIntegrality.IntegralModels.Continuation

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

namespace Germ
variable {E : Estimate X M} {k : ℝ} {F : Germ E k} {γ : ℝ → X}
    {a b c L U : ℝ} {f g : ℝ → M}

structure Along (F : Germ E k) (γ : ℝ → X) (a b L : ℝ) (f : ℝ → M) : Prop where
  init : f a = 1
  bd : ∀ t ∈ Icc a b, E.bd (γ a) (γ t) L (f t)
  near : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t,
    E.gap (γ a) (γ s) (k+L) (f t * F.F (γ t) (γ s)) (f s)

def Short (F : Germ E k) (γ : ℝ → X) (a b L : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ᶠ t in 𝓝[Icc a b] s, E.bd (γ s) (γ t) (L * |t-s|) (F.F (γ s) (γ t))

theorem Along.mono (h : F.Along γ a b L f) (le : L ≤ U) : F.Along γ a b U f := by
  refine ⟨h.init,fun t ht => E.mono (h.bd t ht) le,fun t ht => ?_⟩
  filter_upwards [h.near t ht] with y e using E.relax e (by linarith)

theorem Along.join (h : F.Along γ a b L f) (h' : F.Along γ b c U g)
    (ab : a ≤ b) (bc : b ≤ c) (hu : 0 ≤ U) :
    ∃ w, F.Along γ a c (L+U) w ∧ w c = f b * g c := by
  let w (t : ℝ) := if t ≤ b then f t else f b * g t
  have left {t : ℝ} (ht : t ≤ b) : w t = f t := ite_eq_left ht
  have right {t : ℝ} (ht : b ≤ t) : w t = f b * g t := by
    rcases ht.eq_or_lt with rfl|e
    · rw [left le_rfl,h'.init,mul_one]
    · exact ite_eq_right e.not_ge
  have endb := h.bd b (right_mem_Icc.mpr ab)
  refine ⟨w,⟨(left ab).trans h.init,?_,?_⟩,right bc⟩
  · intro t ht
    rcases le_total t b with tb|bt
    · rw [left tb]
      exact E.mono (h.bd t ⟨ht.1,tb⟩) (by linarith)
    · rw [right bt]
      exact E.mul endb (h'.bd t ⟨bt,ht.2⟩)
  · intro t ht
    have p : ∀ᶠ s in 𝓝 t, s ∈ Icc a b →
        E.gap (γ a) (γ s) (k+(L+U)) (w t * F.F (γ t) (γ s)) (w s) := by
      by_cases tb : t ≤ b
      · filter_upwards [eventually_nhdsWithin_iff.mp (h.near t ⟨ht.1,tb⟩)] with s hs
        intro m
        rw [left tb,left m.2]
        exact E.relax (hs m) (by linarith)
      · filter_upwards [lt_mem_nhds (lt_of_not_ge tb)] with s hs m using (not_lt.mpr m.2 hs).elim
    have q : ∀ᶠ s in 𝓝 t, s ∈ Icc b c →
        E.gap (γ a) (γ s) (k+(L+U)) (w t * F.F (γ t) (γ s)) (w s) := by
      by_cases bt : b ≤ t
      · filter_upwards [eventually_nhdsWithin_iff.mp (h'.near t ⟨bt,ht.2⟩)] with s hs
        intro m
        rw [right bt,right m.1,mul_assoc]
        exact E.relax (E.left endb (hs m)) (by linarith)
      · filter_upwards [gt_mem_nhds (lt_of_not_ge bt)] with s hs m using (not_lt.mpr m.1 hs).elim
    rw [eventually_nhdsWithin_iff]
    filter_upwards [p,q] with s ps qs
    intro m
    rw [← Icc_union_Icc_eq_Icc ab bc] at m
    exact m.elim ps qs

theorem around (F : Germ E k) {t : ℝ} (ht : t ∈ Icc a b) (pos : 0 ≤ L)
    (d : Short F γ a b L) (cont : ContinuousOn γ (Icc a b)) :
    ∀ᶠ s in 𝓝[Icc a b] t,
      ∃ f, F.Along γ (min s t) (max s t) (2*L*(max s t-min s t)) f := by
  have good := (d t ht).and ((cont t ht).eventually (F.law (γ t)))
  obtain ⟨u,v,⟨tu,tv⟩,st,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (eventually_nhdsWithin_iff.mp good)
  filter_upwards [mem_nhdsWithin_of_mem_nhds st,self_mem_nhdsWithin] with s hs sm
  let x := min s t
  let y := max s t
  have ax : a ≤ x := le_min sm.1 ht.1
  have yb : y ≤ b := max_le sm.2 ht.2
  have xt : x ≤ t := min_le_right _ _
  have ty : t ≤ y := le_max_right _ _
  have xy := xt.trans ty
  have inc : Icc x y ⊆ Icc a b := Icc_subset_Icc ax yb
  have smal : Icc x y ⊆ Icc u v :=
    Icc_subset_Icc (le_min hs.1 tu) (max_le hs.2 tv)
  have est (z) (hz : z ∈ Icc x y) : E.bd (γ t) (γ z) (L*(y-x)) (F.F (γ t) (γ z)) := by
    refine E.mono (sub (smal hz) (inc hz)).1 (mul_le_mul_of_nonneg_left ?_ pos)
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  let A := (F.F (γ t) (γ x))⁻¹
  have bd : E.bd (γ x) (γ t) (L*(y-x)) A := E.inv (est x (left_mem_Icc.mpr xy))
  change ∃ f, F.Along γ x y (2*L*(y-x)) f
  refine ⟨fun z => A * F.F (γ t) (γ z),inv_mul_cancel _,?_,?_⟩
  · intro z hz
    exact E.mono (E.mul bd (est z hz)) (by linarith)
  · intro z hz
    have law := (sub (smal hz) (inc hz)).2
    have h := ((cont.mono inc) z hz).eventually law
    filter_upwards [h] with w hw
    rw [mul_assoc A]
    exact E.relax (E.left bd hw) (by nlinarith)

theorem develop (F : Germ E k) (ab : a ≤ b) (pos : 0 ≤ L)
    (d : Short F γ a b L) (cont : ContinuousOn γ (Icc a b)) :
    ∃ f, F.Along γ a b (2*L*(b-a)) f := by
  apply interval_glue ab (fun x y => ∃ f, F.Along γ x y (2*L*(y-x)) f)
  · rintro x y z _ xy yz _ ⟨v,hv⟩ ⟨w,hw⟩
    obtain ⟨f,hf,_⟩ := hv.join hw xy yz (by nlinarith)
    exact ⟨f,hf.mono (by linarith)⟩
  · exact fun t ht => F.around ht pos d cont

end Germ
end SphereIntegrality
end
