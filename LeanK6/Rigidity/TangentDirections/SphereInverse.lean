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

public import LeanK6.Rigidity.TangentDirections.SphereJets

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

namespace Joint

open PlaneFlow

theorem parameter_inverse {u : ℝ × ℂ → ℂ} {s : ℝ}
    (c : ContDiffAt ℝ ∞ u (s,0)) (e : u (s,0) = 0)
    (k : Function.Injective (fderiv ℝ (fun z => u (s,z)) 0)) :
    ∃ v : ℝ × ℂ → ℂ, ContDiffAt ℝ ∞ v (s,0) ∧ v (s,0) = 0 ∧
      ∀ᶠ q in 𝓝 (s,0), u (q.1,v q) = q.2 := by
  let L := fun q : (ℝ × ℂ) × ℂ => u (q.1.1,q.2)-q.1.2
  let p : (ℝ × ℂ) × ℂ := ((s,0),0)
  have d : ContDiffAt ℝ ∞ L p :=
    (c.fun_comp (f := fun q : (ℝ × ℂ) × ℂ => (q.1.1,q.2)) p
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have a : ((fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ (ℝ × ℂ) ℂ)).IsInvertible := by
    rw [←((d.differentiableAt (by simp)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right
      (s,(0:ℂ)) (0:ℂ))).fderiv]
    have h : L ∘ Prod.mk (s,(0:ℂ)) = fun z => u (s,z) := by funext z; simp [L]
    rw [h]
    exact ⟨(LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (fun z => u (s,z)) 0).toLinearMap k).toContinuousLinearEquiv,rfl⟩
  refine ⟨_,d.contDiffAt_implicitFunction (by simp) a,d.implicitFunction_apply_self (by simp) a,?_⟩
  filter_upwards [d.eventually_apply_implicitFunction (by simp) a] with q h
  exact sub_eq_zero.mp (h.trans (show L p = 0 by simp [L,p,e]))

theorem inverse {F : I → Ambient} (h : Joint F) (d : ∀ t, Diffeo (F t)) :
    Joint (fun t => (F t)⁻¹) := by
  intro t p
  let y := (F t)⁻¹ p
  have e : F t y = p := (F t).apply_symm_apply _
  obtain ⟨u,c,k⟩ := h t y
  have h₀ := origin k
  rw [e] at k
  obtain ⟨w,cw,kw⟩ := (d t).backward p
  have f : ContDiffAt ℝ ∞ (fun z => u ((t:ℝ),z)) 0 :=
    c.fun_comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have g : ContDiffAt ℝ ∞ w (u ((t:ℝ),0)) := by rwa [h₀]
  have ht : Tendsto (fun z => u ((t:ℝ),z)) (𝓝 0) (𝓝 0) := by
    simpa only [h₀] using f.continuousAt.tendsto
  have a := inj_of_inverse (f.differentiableAt (by simp)) (g.differentiableAt (by simp)) (by
    filter_upwards [ht.eventually kw,(((continuous_const (y := t)).prodMk
      continuous_id).continuousAt (x := (0:ℂ))).tendsto.eventually k] with z hz jz
    apply OnePoint.coe_injective
    apply (coordinate y).injective
    change coordinate y (w (u ((t:ℝ),z))) = coordinate y z
    change F t (coordinate y z) = coordinate p (u ((t:ℝ),z)) at jz
    change (F t)⁻¹ (coordinate p (u ((t:ℝ),z))) = coordinate y (w (u ((t:ℝ),z))) at hz
    rw [←hz,←jz]
    exact (F t).symm_apply_apply _)
  obtain ⟨v,cv,vb,ev⟩ := parameter_inverse c h₀ a
  have u' : Tendsto (fun q => (q.1,v (parameter q))) (𝓝 (t,(0:ℂ))) (𝓝 (t,(0:ℂ))) := by
    have b : ContinuousAt (fun q => (q.1,v (parameter q))) (t,(0:ℂ)) :=
      continuousAt_fst.prodMk (cv.continuousAt.comp (f := parameter) parameter_continuous.continuousAt)
    simpa [parameter,vb] using b.tendsto
  refine ⟨v,cv,?_⟩
  filter_upwards [u'.eventually k,parameter_continuous.continuousAt.tendsto.eventually ev] with q j j'
  exact (F q.1).symm_apply_eq.mpr ((congrArg (fun z : ℂ => coordinate p z) j').symm.trans j.symm)

end Joint

end Smooth

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
