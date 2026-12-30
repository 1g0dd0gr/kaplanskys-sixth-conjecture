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

public import LeanK6.Rigidity.AnnularTwists.TubeCollar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

def ImmersionAt (γ : ℝ → TwoSphere) (t : ℝ) : Prop :=
  ∃ v : ℝ → ℂ, ContDiffAt ℝ ∞ v t ∧ deriv v t ≠ 0 ∧
    ∀ᶠ u in 𝓝 t, γ u = Smooth.coordinate (γ t) (v u)

structure SimpleClosed (γ : ℝ → TwoSphere) : Prop where
  periodic : Function.Periodic γ (2 * Real.pi)
  simple : ∀ t u, γ t = γ u → Circle.exp t = Circle.exp u
  regular : ∀ t, ImmersionAt γ t

variable {γ : ℝ → TwoSphere} {B : Ambient} {c : ℝ → ℂ}

theorem ImmersionAt.map {t : ℝ} (h : ImmersionAt γ t) (hb : Smooth.Diffeo B) :
    ImmersionAt (fun s => B (γ s)) t := by
  obtain ⟨v,d,n,r⟩ := h
  have a : v t = 0 :=
    OnePoint.coe_injective ((Smooth.coordinate (γ t)).injective
      (r.self_of_nhds.symm.trans (Smooth.coordinate_zero _).symm))
  have b : Tendsto v (𝓝 t) (𝓝 0) := by simpa only [a] using d.continuousAt.tendsto
  obtain ⟨w,dw,k⟩ := hb.forward (γ t)
  let u := w ∘ v
  have du : ContDiffAt ℝ ∞ u t := (show ContDiffAt ℝ ∞ w (v t) from a.symm ▸ dw).comp t d
  have q : ∀ᶠ s in 𝓝 t, B (γ s) = Smooth.coordinate (B (γ t)) (u s) := by
    filter_upwards [r,b.eventually k] with s hs ks
    rw [hs]
    exact ks
  refine ⟨u,du,?_,q⟩
  intro hn
  have u₀ : u t = 0 :=
    OnePoint.coe_injective ((Smooth.coordinate (B (γ t))).injective
      (q.self_of_nhds.symm.trans (Smooth.coordinate_zero _).symm))
  have z : Tendsto u (𝓝 t) (𝓝 0) := by simpa only [u₀] using du.continuousAt.tendsto
  obtain ⟨w',dw',k'⟩ := hb.backward (B (γ t))
  have p : v =ᶠ[𝓝 t] w' ∘ u := by
    filter_upwards [r,q,z.eventually k'] with s hs ks es
    change B.symm (Smooth.coordinate (B (γ t)) (u s)) =
      Smooth.coordinate (B.symm (B (γ t))) (w' (u s)) at es
    rw [← ks,B.symm_apply_apply,B.symm_apply_apply] at es
    exact OnePoint.coe_injective ((Smooth.coordinate (γ t)).injective (hs.symm.trans es))
  have g := (du.differentiableAt (by simp)).hasDerivAt
  have d'' := (dw'.differentiableAt (by simp)).hasFDerivAt
  have y := d''.comp_hasDerivAt_of_eq t g u₀.symm
  apply n
  rw [p.deriv_eq,y.deriv,hn,map_zero]

theorem ImmersionAt.plane {t : ℝ} (h : ImmersionAt γ t)
    (hb : Smooth.Diffeo B) (e : ∀ t, B (γ t) = (c t : TwoSphere)) :
    ContDiffAt ℝ ∞ c t ∧ deriv c t ≠ 0 := by
  obtain ⟨v,d,n,r⟩ := h.map hb
  have p : c =ᶠ[𝓝 t] (fun s => c t + v s) := by
    filter_upwards [r] with s hs
    rw [e,e,Smooth.coordinate_finite] at hs
    exact OnePoint.coe_injective hs
  refine ⟨(contDiffAt_const.add d).congr_of_eventuallyEq p,?_⟩
  have g := (d.differentiableAt (by simp)).hasDerivAt.const_add (c t)
  rwa [p.deriv_eq,g.deriv]

theorem SimpleClosed.plane (h : SimpleClosed γ)
    (hb : Smooth.Diffeo B) (e : ∀ t, B (γ t) = (c t : TwoSphere)) :
    Curve c where
  smooth := contDiff_iff_contDiffAt.mpr fun t => ((h.regular t).plane hb e).1
  periodic := fun t => OnePoint.coe_injective
    ((e _).symm.trans ((congrArg B (h.periodic t)).trans (e t)))
  regular := fun t => ((h.regular t).plane hb e).2
  simple := fun t u a => h.simple t u (B.injective
    ((e t).trans ((congrArg OnePoint.some a).trans (e u).symm)))

theorem SimpleClosed.exists_twist {α : Type*} (p : List α) (hn : 0 < p.length)
    (h : SimpleClosed γ) (ha : ∀ t i, γ t ≠ (center (Start p) i : TwoSphere))
    (K : Set TwoSphere) (hK : IsClosed K) (hγK : ∀ t, γ t ∉ K) :
    ∃ (A : Collar) (f : framedHomeos p), SmoothShell A ∧ A.Avoids (Start p) ∧
      (∀ t, A.point (mid t) = γ t) ∧ A.Dehn f.val ∧
      ∀ z ∈ shell, A.point z ∉ K := by
  let i : Fin p.length := ⟨0,hn⟩
  let q := center (Start p) i
  let T := Punctured.window q 1 one_ne_zero
  have d : Smooth.Diffeo T := Smooth.inversion_diffeo.comp (Smooth.relative_diffeo _ _ _)
  have a : ∀ t, ∃ z : ℂ, (z : TwoSphere) = T (γ t) := by
    intro t
    apply OnePoint.ne_infty_iff_exists.mp
    intro e
    exact ha t i (T.injective (e.trans (Punctured.window_at q 1 one_ne_zero).symm))
  choose u b using a
  have e : ∀ t, T.symm (u t) = γ t := fun t => T.symm_apply_eq.mpr (b t)
  obtain ⟨A,f,s,v,w,m,r⟩ := (h.plane d (fun t => (b t).symm)).exists_twist p d
    (fun t j => (e t).symm ▸ ha t j) K hK (fun t => (e t).symm ▸ hγK t)
  exact ⟨A,f,s,v,fun t => (w t).trans (e t),m,r⟩

theorem mid_simple (B : Ambient) (hB : Smooth.Diffeo B) :
    SimpleClosed (fun t => B.symm (mid t)) := by
  have m : (3/2 : ℂ) ≠ 0 := by norm_num
  refine ⟨?_,?_,?_⟩
  · intro t
    simp only [mid,Circle.periodic_exp t]
  · intro t u h
    exact Subtype.ext (mul_left_cancel₀ m (OnePoint.coe_injective (B.symm.injective h)))
  intro t
  have d : ContDiff ℝ ∞ mid := by
    change ContDiff ℝ ∞ (fun s => mid s)
    simp only [mid,Circle.coe_exp]
    exact contDiff_const.mul (ContDiff.cexp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have a : HasDerivAt (fun s => mid s) ((3/2 : ℂ) * ((Circle.exp t : ℂ) * Complex.I)) t := by
    simpa only [mid,Circle.coe_exp,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).const_mul (3/2 : ℂ)
  have k : ImmersionAt (fun u => (mid u : TwoSphere)) t := by
    refine ⟨fun s => mid s - mid t,d.contDiffAt.sub contDiffAt_const,?_,?_⟩
    · rw [(a.sub_const _).deriv]
      exact mul_ne_zero m (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero)
    exact Eventually.of_forall fun s => by rw [Smooth.coordinate_finite,add_sub_cancel]
  exact k.map hB.inv

theorem mid_band (t : ℝ) : mid t ∈ band := by
  rw [band,mem_ofPred_eq,mid_norm]
  norm_num

theorem SmoothShell.core {A : Collar} (h : SmoothShell A) :
    SimpleClosed (fun t => A.point (mid t)) := by
  obtain ⟨T,f,d,u,e⟩ := h
  have hs (t : ℝ) : mid t ∈ shell := Collar.band_shell (mid_band t)
  have k : Curve mid := (mid_simple 1 Smooth.Diffeo.refl).plane
    Smooth.Diffeo.refl (fun _ => rfl)
  refine ⟨fun t => congrArg A.point (k.periodic t),
    fun t v eq => k.simple _ _ (A.inj (hs t) (hs v) eq),fun t => ?_⟩
  let c := f ∘ mid
  have j := u.regular _ (hs t)
  have a : ContDiffAt ℝ ∞ c t := j.smooth.comp _ k.smooth.contDiffAt
  have b := (j.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (k.smooth.differentiable (by simp) t).hasDerivAt
  have i : ImmersionAt (fun s => (c s : TwoSphere)) t := by
    refine ⟨fun v => c v - c t,a.sub contDiffAt_const,?_,?_⟩
    · rw [(b.sub_const _).deriv]
      exact fun q => k.regular t (j.nonsingular (q.trans (map_zero _).symm))
    exact Eventually.of_forall fun s => by rw [Smooth.coordinate_finite,add_sub_cancel]
  have eq : (fun s => A.point (mid s)) = (fun s => T.symm (c s)) :=
    funext fun s => (T.symm_apply_eq.mpr (e _ (hs s)).symm).symm
  rw [eq]
  exact i.map d.inv

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
