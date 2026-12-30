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

public import LeanK6.Rigidity.TangentDirections.PlaneGerm
public import LeanK6.Rigidity.TangentDirections.Comparison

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

def Joint (F : I → Ambient) : Prop :=
  ∀ (t : I) (p : TwoSphere), ∃ u : ℝ × ℂ → ℂ, ContDiffAt ℝ ∞ u ((t:ℝ),0) ∧
    ∀ᶠ q : I × ℂ in 𝓝 (t,0), F q.1 (coordinate p q.2) =
      coordinate (F t p) (u ((q.1:ℝ),q.2))

namespace Joint

variable {F G : I → Ambient} {f : Ambient} {p : TwoSphere} {t : I} {u : ℝ × ℂ → ℂ}

theorem origin (h : ∀ᶠ q : I × ℂ in 𝓝 (t,0), F q.1 (coordinate p q.2) =
    coordinate (F t p) (u ((q.1:ℝ),q.2))) : u ((t:ℝ),0) = 0 := by
  have e : F t (coordinate p (0:ℂ)) = coordinate (F t p) (u ((t:ℝ),0)) := h.self_of_nhds
  rw [coordinate_zero] at e
  exact OnePoint.coe_injective ((coordinate (F t p)).injective
    (e.symm.trans (coordinate_zero _).symm))

theorem constant (h : Global f) : Joint (fun _ => f) := by
  intro t p
  obtain ⟨v,c,k⟩ := h p
  exact ⟨v ∘ Prod.snd,c.comp ((t:ℝ),(0:ℂ)) contDiffAt_snd,
    (continuousAt_snd (p := (t,(0:ℂ)))).tendsto.eventually k⟩

theorem reverse (h : Joint F) : Joint (F ∘ unitInterval.symm) := by
  intro t p
  obtain ⟨v,c,k⟩ := h (unitInterval.symm t) p
  let a (q : ℝ × ℂ) := (1-q.1,q.2)
  have d : ContDiff ℝ ∞ a := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have e : Continuous (fun q : I × ℂ => (unitInterval.symm q.1,q.2)) :=
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd
  exact ⟨v ∘ a,c.comp (f := a) ((t:ℝ),0) d.contDiffAt,(e.continuousAt (x := (t,0))).tendsto.eventually k⟩

theorem comp (h : Joint F) (g : Joint G) : Joint (fun t => F t * G t) := by
  intro t p
  obtain ⟨v,c,k⟩ := g t p
  obtain ⟨w,d,e⟩ := h t (G t p)
  have h₀ := origin k
  let a (q : ℝ × ℂ) := (q.1,v q)
  have b : ContDiffAt ℝ ∞ a ((t:ℝ),0) := contDiffAt_fst.prodMk c
  have m : ContDiffAt ℝ ∞ w (a ((t:ℝ),0)) := by simpa [a,h₀] using d
  have u : Tendsto (fun q : I × ℂ => (q.1,v ((q.1:ℝ),q.2))) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have l : ContinuousAt (fun q : I × ℂ => (q.1,v ((q.1:ℝ),q.2))) (t,0) :=
      continuousAt_fst.prodMk (c.continuousAt.comp (f := fun q : I × ℂ => ((q.1:ℝ),q.2))
        (continuous_fst.subtypeVal.prodMk continuous_snd).continuousAt)
    simpa only [h₀] using l.tendsto
  refine ⟨w ∘ a,m.comp _ b,?_⟩
  filter_upwards [k,u.eventually e] with q hq lq
  rw [Homeomorph.mul_apply,hq]
  exact lq

theorem continuous (h : Joint F) : Continuous fun q : I × TwoSphere => F q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,p⟩
  obtain ⟨v,c,k⟩ := h t p
  let A := coordinate p
  have e := (IsOpenEmbedding.id (X := I)).prodMap
    (A.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe (X := ℂ)))
  have j : ContinuousAt (fun q : I × ℂ => F q.1 (coordinate p q.2)) (t,0) := by
    have u : ContinuousAt (fun q : I × ℂ => v ((q.1:ℝ),q.2)) (t,0) :=
      c.continuousAt.comp (f := fun q : I × ℂ => ((q.1:ℝ),q.2)) (continuous_fst.subtypeVal.prodMk continuous_snd).continuousAt
    exact ((coordinate (F t p)).continuous.continuousAt.comp
      (OnePoint.continuous_coe.continuousAt.comp u)).congr_of_eventuallyEq k
  have a : ContinuousAt (fun q : I × TwoSphere => F q.1 q.2) (t,coordinate p (0:ℂ)) :=
    (e.continuousAt_iff (x := (t,0))).mp j
  rwa [coordinate_zero] at a

theorem slice (h : Joint F) (s : I) : Global (F s) := by
  intro z
  obtain ⟨v,c,k⟩ := h s z
  refine ⟨fun w => v ((s:ℝ),w),c.fun_comp _ (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  exact ((continuous_const (y := s)).prodMk continuous_id).continuousAt.tendsto.eventually k

end Joint

end Smooth

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
