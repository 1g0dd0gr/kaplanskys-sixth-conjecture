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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedChart
public import LeanK6.Rigidity.Cohomology.Sphere.Node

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open Topology Filter Rotate.Node
open scoped OnePoint

variable {S : Type*} [TopologicalSpace S]

theorem continuous_extend [CompactSpace S] [T2Space S] (f : S → ℂ ≃ₜ ℂ)
    (hf : Continuous fun q : S × ℂ => f q.1 q.2)
    (hg : Continuous fun q : S × ℂ => (f q.1).symm q.2) :
    Continuous fun q : S × TwoSphere => (f q.1).onePointCongr q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,z⟩
  cases z using OnePoint.rec with
  | coe z =>
    have e := (IsOpenEmbedding.id (X := S)).prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ))
    apply (e.continuousAt_iff (x := (s,z))).mp
    exact (OnePoint.continuous_coe.comp hf).continuousAt
  | infty =>
    apply continuousAt_def.mpr
    intro U hU
    obtain ⟨V,hV,ho,hi⟩ := mem_nhds_iff.mp hU
    have hk := (OnePoint.isOpen_def.mp ho).1 hi
    let b (q : S × ℂ) := (q.1,((f q.1).symm q.2 : TwoSphere))
    have hb : Continuous b := continuous_fst.prodMk (OnePoint.continuous_coe.comp hg)
    have hc := (isCompact_univ (X := S) |>.prod hk).image hb
    apply mem_nhds_iff.mpr
    refine ⟨_,?_,hc.isClosed.isOpen_compl,?_⟩
    · rintro ⟨u,w⟩ hw
      apply hV
      cases w using OnePoint.rec with
      | infty => exact hi
      | coe w =>
        by_contra he
        apply hw
        exact ⟨(u,f u w),⟨Set.mem_univ _,he⟩,
          Prod.ext rfl (congrArg OnePoint.some ((f u).symm_apply_apply w))⟩
    rintro ⟨⟨u,w⟩,_,e⟩
    exact OnePoint.coe_ne_infty _ (congrArg Prod.snd e)

def finitePart (f : TwoSphere ≃ₜ TwoSphere) (hf : f ∞ = ∞) (z : ℂ) : ℂ :=
  (OnePoint.ne_infty_iff_exists.mp (show f z ≠ ∞ from
    fun e => OnePoint.coe_ne_infty z (f.injective (e.trans hf.symm)))).choose

theorem finitePart_eq (f : TwoSphere ≃ₜ TwoSphere) (hf : f ∞ = ∞) (z : ℂ) :
    (finitePart f hf z : TwoSphere) = f z :=
  (OnePoint.ne_infty_iff_exists.mp (show f z ≠ ∞ from
    fun e => OnePoint.coe_ne_infty z (f.injective (e.trans hf.symm)))).choose_spec

theorem finitePart_bijective (f : TwoSphere ≃ₜ TwoSphere) (hf : f ∞ = ∞) :
    Function.Bijective (finitePart f hf) := by
  constructor
  · intro z w h
    exact OnePoint.coe_injective (f.injective ((finitePart_eq _ hf z).symm.trans
      ((congrArg OnePoint.some h).trans (finitePart_eq _ hf w))))
  intro z
  have he : f.symm ∞ = ∞ := f.symm_apply_eq.mpr hf.symm
  refine ⟨finitePart f.symm he z,OnePoint.coe_injective ?_⟩
  rw [finitePart_eq,finitePart_eq,Homeomorph.apply_symm_apply]

theorem finitePart_continuous (f : S → TwoSphere ≃ₜ TwoSphere)
    (hf : ∀ s, f s ∞ = ∞)
    (hc : Continuous fun q : S × TwoSphere => f q.1 q.2) :
    Continuous fun q : S × ℂ => finitePart (f q.1) (hf q.1) q.2 := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
  refine (hc.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))).congr ?_
  exact fun q => (finitePart_eq _ (hf _) q.2).symm

def restrictFamily (f : S → TwoSphere ≃ₜ TwoSphere)
    (hf : ∀ s, f s ∞ = ∞)
    (hc : Continuous fun q : S × TwoSphere => f q.1 q.2)
    (h : ∃ R : ℝ, 0 < R ∧ ∀ s (z : ℂ), R ≤ ‖z‖ → f s z = (z : TwoSphere)) :
    PlaneFamily S where
  move s := finitePart (f s) (hf s)
  continuous := finitePart_continuous f hf hc
  bijective s := finitePart_bijective _ _
  support := by
    obtain ⟨R,hR,h⟩ := h
    exact ⟨R,hR,fun s z hz => OnePoint.coe_injective
      ((finitePart_eq _ (hf s) z).trans (h s z hz))⟩

namespace Punctured

def relative (p u : ℂ) (hu : u ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := (z-p)/u
  invFun z := p + u*z
  left_inv z := by dsimp only; rw [mul_div_cancel₀ _ hu,add_sub_cancel]
  right_inv z := by dsimp only; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hu]
  continuous_toFun := (continuous_id.sub continuous_const).div_const _
  continuous_invFun := continuous_const.add (continuous_const.mul continuous_id)

def window (p u : ℂ) (hu : u ≠ 0) : TwoSphere ≃ₜ TwoSphere :=
  (relative p u hu).onePointCongr.trans inversion

theorem window_finite {p u z : ℂ} (hu : u ≠ 0) (hz : z ≠ p) :
    window p u hu z = (↑(u/(z-p)) : TwoSphere) := by
  change reciprocal ((z-p)/u) = _
  rw [reciprocal_of_ne (div_ne_zero (sub_ne_zero.mpr hz) hu),inv_div]

theorem window_symm_finite {p u z : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) :
    (window p u hu).symm z = (↑(p+u/z) : TwoSphere) := by
  change (relative p u hu).onePointCongr.symm (reciprocal z) = _
  rw [reciprocal_of_ne hz,div_eq_mul_inv]
  rfl

theorem window_at (p u : ℂ) (hu : u ≠ 0) : window p u hu p = ∞ := by
  change reciprocal ((p-p)/u) = _
  rw [sub_self,zero_div,reciprocal_zero]

theorem continuous_window [CompactSpace S] [T2Space S]
    {p u : S → ℂ} (hp : Continuous p) (hu : Continuous u) (hn : ∀ s, u s ≠ 0) :
    Continuous fun q : S × TwoSphere => window (p q.1) (u q.1) (hn q.1) q.2 := by
  apply inversion.continuous.comp
  refine continuous_extend (fun s => relative (p s) (u s) (hn s)) ?_ ?_
  · exact (continuous_snd.sub (hp.comp continuous_fst)).div
      (hu.comp continuous_fst) (fun q => hn q.1)
  exact (hp.comp continuous_fst).add ((hu.comp continuous_fst).mul continuous_snd)

variable {m : ℕ}

def chart (x : Ordered (m+1)) : TwoSphere ≃ₜ TwoSphere :=
  window (center x 0) (tangent x 0) (tangent_ne x 0)

theorem chart_first (x : Ordered (m+1)) : chart x (center x 0) = ∞ :=
  window_at _ _ _

theorem chart_mark (x : Ordered (m+1)) (i : Fin m) :
    chart x (center x i.succ) = (point x i : TwoSphere) :=
  window_finite _ (Function.Injective.ne x.1.property (Fin.succ_ne_zero _))

theorem chart_symm_mark (x : Ordered (m+1)) (i : Fin m) :
    (chart x).symm (point x i) = (center x i.succ : TwoSphere) :=
  (chart x).symm_apply_eq.mpr (chart_mark x i).symm

theorem continuous_chart [CompactSpace S] [T2Space S]
    {v : S → Ordered (m+1)} (hv : Continuous v) :
    Continuous fun q : S × TwoSphere => chart (v q.1) q.2 :=
  continuous_window ((continuous_center 0).comp hv) ((continuous_tangent 0).comp hv)
    (fun _ => tangent_ne _ _)

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
