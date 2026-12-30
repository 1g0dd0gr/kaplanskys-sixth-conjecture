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
public import LeanK6.SphereIntegrality.NormDeformations.Model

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

theorem FlatAt.on_convex {ι : Type} [Fintype ι] {B : Pieces K W ι} {w : ι → ℂ}
    {F : ℂ → Bld K W n} {S : Set ℂ} {a b : ℂ} (c : Convex ℝ S)
    (f : ∀ t ∈ S, FlatAt F w t B) (ha : a ∈ S) (hb : b ∈ S) :
    B.rescale (F a) (fun i => ⟪b-a,w i⟫) = F b := by
  obtain ⟨k,r⟩ := (f _ ha).ortho.rescaled (fun i => ⟪b-a,w i⟫)
  refine r.unique (Pieces.shifts_of_log ?_) k (f _ hb).ortho
  intro i u hu ne
  let l := AffineMap.lineMap (k := ℝ) a b
  have cl : Continuous l := continuous_const.lineMap continuous_const continuous_id
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      logN (F (l t)) u = logN (F a) u + ⟪l t-a,w i⟫ := by
    refine interval_propagate (fun r => logN (F (l r)) u = logN (F a) u + ⟪l r-a,w i⟫)
      ?_ (x := 0) (by simp) ht (by simp [l])
    intro x hx
    have h := f (l x) (c.lineMap_mem ha hb hx)
    filter_upwards [((cl.tendsto x).eventually h).filter_mono nhdsWithin_le_nhds] with y hy
    have g := hy.2.log hu ne
    simp only [inner_sub_left] at g ⊢
    constructor <;> intro q <;> linarith
  simpa only [l,AffineMap.lineMap_apply_one] using e 1 (right_mem_Icc.mpr zero_le_one)

namespace Model
variable {M T : Model X K W n} {x : X} {v : ℂ} {F H : X × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

def fromSlice (M : Model X K W n) (F : X × ℂ → Bld K W n) (v : ℂ) (B : Pieces K W M.ι)
    (z : X × ℂ) : Bld K W n := B.rescale (F (z.1,v)) (fun i => ⟪z.2-v,M.w i z.1⟫)

omit [TopologicalSpace X] in
theorem rep_change (h : M.D.Ortho (M.N x)) (L : W ≃ₗ[K] W) (t v : ℂ) :
    M.rep L (x,t) = (M.D.move L).rescale (M.rep L (x,v)) (fun i => ⟪t-v,M.w i x⟫) := by
  obtain ⟨k,r⟩ := ((ortho h v).push L).rescaled (fun i => ⟪t-v,M.w i x⟫)
  exact ((shifts h v t).push L).unique r ((ortho h t).push L) k

theorem Has.recover (h : M.Has (x,v) F L) (g : M.Regular x)
    {B : Pieces K W M.ι} (e : B.Matches (M.D.move L) (F (x,v))) (t : ℂ) :
    M.Fits (x,t) (M.fromSlice F v B) := by
  have a := e.rev (e.ortho (h.flat g.ortho).ortho)
  have c : Tendsto (fun z : X × ℂ => (z.1,v)) (𝓝 (x,t)) (𝓝 (x,v)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  have k := (h.near g).map c
  have b := (continuous_fst.tendsto (x,t)).eventually g.2.1
  refine ⟨L.trans a.equiv,?_⟩
  unfold Has at *
  filter_upwards [c.eventually h,a.near k,b] with z hz az bz
  change F (z.1,v) = M.rep L (z.1,v) at hz
  have o : (M.D.move L).Ortho (F (z.1,v)) := by rw [hz]; exact (ortho bz v).push L
  change B.rescale (F (z.1,v)) _ = Bld.act a.equiv (M.rep L (z.1,z.2))
  rw [rep_change bz L z.2 v,← hz]
  exact (az.push_rescale o a.equiv (fun _ => rfl) _).symm

theorem Has.slice (h : M.Has (x,v) F L) (g : M.Regular x) :
    ∀ᶠ z in 𝓝 (x,v), (M.D.move L).Ortho (F (z.1,v)) ∧
      (M.D.move L).Ortho (F z) ∧ (M.D.move L).Shifts (F (z.1,v)) (F z)
        (fun i => ⟪z.2-v,M.w i z.1⟫) := by
  have c : Tendsto (fun z : X × ℂ => (z.1,v)) (𝓝 (x,v)) (𝓝 (x,v)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  unfold Has at h
  filter_upwards [h,c.eventually h,(continuous_fst.tendsto (x,v)).eventually g.2.1] with z hz k o
  rw [hz,k]
  exact ⟨(ortho o v).push _,(ortho o z.2).push _,(shifts o v z.2).push _⟩

theorem Has.agree (h : M.Has (x,v) F L) (k : M.Has (x,v) H J)
    (g : M.Regular x) (e : (M.D.move J).Matches (M.D.move L) (F (x,v)))
    (a : ∀ᶠ y in 𝓝 x, F (y,v) = H (y,v)) : F =ᶠ[𝓝 (x,v)] H := by
  have c : Tendsto (fun z : X × ℂ => (z.1,v)) (𝓝 (x,v)) (𝓝 (x,v)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  refine ((h.near g).map c).agree (p := fun z i => ⟪z.2-v,M.w i z.1⟫)
    e ?_ (h.slice g) ?_
  · intro i
    have t := (continuous_snd.tendsto (x,v)).sub (tendsto_const_nhds (x := v))
    have w := (g.2.2 i).tendsto.comp (continuous_fst.tendsto (x,v))
    have d := t.inner (𝕜 := ℝ) w
    simp only [sub_self,inner_zero_left,Function.comp_apply] at d
    exact d
  · filter_upwards [k.slice g,(continuous_fst.tendsto (x,v)).eventually a] with z kz az
    change (M.D.move J).Ortho (H z) ∧ (M.D.move J).Shifts (F (z.1,v)) _ _
    rw [az]
    exact kz.2

end Model

end Tilt
end SphereIntegrality
end
