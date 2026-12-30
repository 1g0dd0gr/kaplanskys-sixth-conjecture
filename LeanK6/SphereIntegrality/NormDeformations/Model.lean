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
public import LeanK6.SphereIntegrality.LocalDecompositions.Image

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W X : Type} [TopologicalSpace X] [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ}

structure Model (X K W : Type) [NormedField K] [IsUltrametricDist K] [AddCommGroup W]
    [Module K W] (n : ℕ) where
  N : X → Bld K W n
  ι : Type
  [fin : Fintype ι]
  D : Pieces K W ι
  w : ι → X → ℂ

attribute [instance] Model.fin
namespace Model
variable {M T : Model X K W n} {x : X} {v : ℂ} {F H : X × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

def val (M : Model X K W n) (z : X × ℂ) : Bld K W n :=
  M.D.rescale (M.N z.1) (fun i => ⟪z.2,M.w i z.1⟫)

def rep (M : Model X K W n) (L : W ≃ₗ[K] W) (z : X × ℂ) :=
  Bld.act L (M.val z)

def Has (M : Model X K W n) (z : X × ℂ) (F : X × ℂ → Bld K W n) (L : W ≃ₗ[K] W) : Prop :=
  F =ᶠ[𝓝 z] M.rep L

def Fits (M : Model X K W n) (z : X × ℂ) (F : X × ℂ → Bld K W n) : Prop :=
  ∃ L, M.Has z F L

def Similar (M T : Model X K W n) (x : X) : Prop :=
  ∃ L, ∀ᶠ y in 𝓝 x, ∀ t, M.val (y,t) = T.rep L (y,t)

def Regular (M : Model X K W n) (x : X) : Prop :=
  NearNorm M.N (𝓝 x) (M.N x) ∧ (∀ᶠ y in 𝓝 x, M.D.Ortho (M.N y)) ∧
    ∀ i, ContinuousAt (M.w i) x

def pull {Y : Type} (M : Model X K W n) (f : Y → X) : Model Y K W n where
  N := M.N ∘ f
  ι := M.ι
  D := M.D
  w i := M.w i ∘ f

theorem Similar.symm (h : M.Similar T x) : T.Similar M x := by
  obtain ⟨A,e⟩ := h
  refine ⟨A.symm,?_⟩
  filter_upwards [e] with y hy t
  rw [rep,hy,rep,push_inv]

theorem Similar.fits (h : M.Similar T x) (k : M.Fits (x,v) F) : T.Fits (x,v) F := by
  obtain ⟨A,e⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨A.trans B,?_⟩
  unfold Has at *
  filter_upwards [k,(continuous_fst.tendsto (x,v)).eventually e] with z kz ez
  exact kz.trans (congrArg (Bld.act B) (ez z.2))

theorem Fits.congr {z : X × ℂ} (h : M.Fits z F) (e : F =ᶠ[𝓝 z] H) : M.Fits z H := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,e.symm.trans h⟩

theorem Regular.pull {Y : Type} [TopologicalSpace Y] {y : Y} {f : Y → X}
    (h : M.Regular (f y)) (e : ContinuousAt f y) : (M.pull f).Regular y :=
  ⟨h.1.map e,e.eventually h.2.1,fun i => (h.2.2 i).comp e⟩

theorem Regular.ortho (h : M.Regular x) : M.D.Ortho (M.N x) := h.2.1.self_of_nhds

omit [TopologicalSpace X] in
theorem at_zero (h : M.D.Ortho (M.N x)) : M.val (x,0) = M.N x := by
  simp only [val,inner_zero_left]
  exact h.rescale_zero

omit [TopologicalSpace X] in
theorem ortho (h : M.D.Ortho (M.N x)) (v : ℂ) : M.D.Ortho (M.val (x,v)) :=
  (h.rescaled _).1

omit [TopologicalSpace X] in
theorem shifts (h : M.D.Ortho (M.N x)) (v t : ℂ) :
    M.D.Shifts (M.val (x,v)) (M.val (x,t)) (fun i => ⟪t-v,M.w i x⟫) := by
  simp only [inner_sub_left]
  exact (h.rescaled (fun i => ⟪v,M.w i x⟫)).2.diff (h.rescaled (fun i => ⟪t,M.w i x⟫)).2

theorem Regular.near (h : M.Regular x) (v : ℂ) :
    NearNorm M.val (𝓝 (x,v)) (M.val (x,v)) := by
  have a := continuous_fst.tendsto (x,v)
  refine (h.1.map a).rescale h.ortho (a.eventually h.2.1) ?_
  intro i
  exact (continuous_snd.tendsto (x,v)).inner ((h.2.2 i).tendsto.comp a)

theorem Has.near (h : M.Has (x,v) F L) (g : M.Regular x) :
    NearNorm F (𝓝 (x,v)) (F (x,v)) := by
  unfold Has at h
  rw [h.eq_of_nhds]
  exact ((g.near v).push L).congr h.symm

theorem Has.flat (h : M.Has (x,v) F L) (g : M.D.Ortho (M.N x)) :
    FlatAt (fun t => F (x,t)) (fun i => M.w i x) v (M.D.move L) := by
  unfold Has at h
  have e : Tendsto (fun t => (x,t)) (𝓝 v) (𝓝 (x,v)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [e.eventually h] with t ht
  rw [ht,h.eq_of_nhds]
  exact ⟨(ortho g t).push L,(shifts g v t).push L⟩

end Model

end Tilt
end SphereIntegrality
end
