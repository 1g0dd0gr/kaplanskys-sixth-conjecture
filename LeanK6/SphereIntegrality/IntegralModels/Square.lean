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
public import LeanK6.SphereIntegrality.IntegralModels.Deviation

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

variable {d s r : ℝ} {H : ℝ → ℝ → X}
    (cH : ContinuousOn (Function.uncurry H) (Icc c d ×ˢ Icc a b))

include cH in
theorem row_cont (hr : r ∈ Icc c d) : ContinuousOn (H r) (Icc a b) :=
  cH.comp (continuousOn_const.prodMk (continuousOn_id' _))
    (fun _ hx => ⟨hr,hx⟩)

include cH in
theorem col_cont (hs : s ∈ Icc a b) :
    ContinuousOn (fun r => H r s) (Icc c d) :=
  cH.comp ((continuousOn_id' _).prodMk continuousOn_const)
    (fun _ hx => ⟨hx,hs⟩)

include cH in
theorem compare_near (hr : r ∈ Icc c d) (h : F.Along (H r) a b L f)
    (hl : 0 ≤ L) (hs : s ∈ Icc a b) :
    ∀ᶠ t in 𝓝[Icc a b] s, ∀ᶠ v in 𝓝[Icc c d] r, ∀ g, F.Along (H v) a b L g →
      E.gap (H r a) (H v a) (k+4*L+5)
        (F.delta (H r) (H v) f g s) (F.delta (H r) (H v) f g t) := by
  have near : Function.uncurry H ⁻¹' F.patch (H r s) ∈ 𝓝[Icc c d ×ˢ Icc a b] (r,s) :=
    (cH (r,s) ⟨hr,hs⟩).preimage_mem_nhdsWithin (F.patch_nhds _)
  obtain ⟨V,hV,Z,hZ,w⟩ := mem_nhdsWithin_prod_iff.mp near
  obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hZ
  obtain ⟨i,j,hij,hij',sub⟩ := exists_Icc_mem_subset_of_mem_nhds hO
  have tV : r ∈ V := mem_of_mem_nhdsWithin hr hV
  filter_upwards [mem_nhdsWithin_of_mem_nhds hij',self_mem_nhdsWithin] with t h1 h2
  have seg := uIcc_subset_Icc hs h2
  have z (u) (hu : u ∈ uIcc s t) : u ∈ Z :=
    hsub ⟨sub (uIcc_subset_Icc hij h1 hu),seg hu⟩
  have patch₁ (u) (hu : u ∈ uIcc s t) : H r u ∈ F.patch (H r s) :=
    w (show (r,u) ∈ V ×ˢ Z from ⟨tV,z u hu⟩)
  have e := ((col_cont cH h2) r hr).eventually (patch_gap (patch₁ t right_mem_uIcc))
  filter_upwards [hV,e,self_mem_nhdsWithin] with v hv ev vm
  intro g hg
  exact compare_patch h hg (row_cont cH hr) (row_cont cH vm) seg
    left_mem_uIcc right_mem_uIcc patch₁
    (fun u hu => w (show (v,u) ∈ V ×ˢ Z from ⟨hv,z u hu⟩)) ev hl

include cH in
theorem end_near (ab : a ≤ b) (hr : r ∈ Icc c d) (h : F.Along (H r) a b L f)
    (hl : 0 ≤ L) {x y : X} (hx : ∀ v ∈ Icc c d, H v a = x)
    (hy : ∀ v ∈ Icc c d, H v b = y) :
    ∀ᶠ v in 𝓝[Icc c d] r, ∀ g, F.Along (H v) a b L g →
      E.gap x y (k+5*L+5) (f b) (g b) := by
  let P (t : ℝ) := ∀ᶠ v in 𝓝[Icc c d] r, ∀ g, F.Along (H v) a b L g →
    E.gap (H r a) (H v a) (k+4*L+5) 1 (F.delta (H r) (H v) f g t)
  have start : P a := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    intro g hg
    rw [delta,h.init,hg.init,hx _ hr,hx _ hv,F.self,inv_one,one_mul,one_mul]
    exact E.refl
  have loc : ∀ t ∈ Icc a b, ∀ᶠ u in 𝓝[Icc a b] t, P t ↔ P u := by
    intro t ht
    filter_upwards [compare_near cH hr h hl ht] with u e
    constructor
    · intro q
      filter_upwards [q,e] with v q₁ e₁
      exact fun g hg => E.trans (q₁ g hg) (e₁ g hg)
    · intro q
      filter_upwards [q,e] with v q₁ e₁
      exact fun g hg => E.trans (q₁ g hg) (E.symm (e₁ g hg))
  have fin := interval_propagate P loc (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) start
  filter_upwards [fin,self_mem_nhdsWithin] with v hv vm
  intro g hg
  have e := E.right (E.symm (hv g hg)) (hg.bd b (right_mem_Icc.mpr ab))
  rw [delta,hy _ hr,hy _ vm,F.self,mul_one,inv_mul_cancel_right,one_mul,hx _ hr] at e
  exact E.relax e (by linarith)

include cH in
theorem homotopy (ab : a ≤ b) (cd : c ≤ d) (hl : 0 ≤ L)
    {x y : X} (hx : ∀ v ∈ Icc c d, H v a = x) (hy : ∀ v ∈ Icc c d, H v b = y)
    (ex : ∀ v ∈ Icc c d, ∃ u, F.Along (H v) a b L u)
    (hf : F.Along (H c) a b L f) (hg : F.Along (H d) a b L g) :
    E.gap x y (k+5*L+5) (f b) (g b) := by
  let P (r : ℝ) := ∃ w, F.Along (H r) a b L w ∧ E.gap x y (k+5*L+5) (f b) (w b)
  have loc : ∀ r ∈ Icc c d, ∀ᶠ v in 𝓝[Icc c d] r, P r ↔ P v := by
    intro r hr
    obtain ⟨w,hw⟩ := ex _ hr
    have step := end_near cH ab hr hw hl hx hy
    have same := step.self_of_nhdsWithin hr
    filter_upwards [step,self_mem_nhdsWithin] with v ev hv
    constructor
    · rintro ⟨u,hu,e⟩
      obtain ⟨w',h'⟩ := ex _ hv
      exact ⟨w',h',E.trans e (E.trans (E.symm (same u hu)) (ev w' h'))⟩
    · rintro ⟨u,hu,e⟩
      exact ⟨w,hw,E.trans e (E.symm (ev u hu))⟩
  obtain ⟨u,hu,e⟩ := interval_propagate P loc (left_mem_Icc.mpr cd)
    (right_mem_Icc.mpr cd) ⟨f,hf,E.refl⟩
  have hd := right_mem_Icc.mpr cd
  exact E.trans e ((end_near cH ab hd hu hl hx hy).self_of_nhdsWithin hd g hg)

end Germ
end SphereIntegrality
end
