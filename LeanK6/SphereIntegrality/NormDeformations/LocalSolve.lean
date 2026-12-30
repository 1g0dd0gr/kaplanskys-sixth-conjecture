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
public import LeanK6.SphereIntegrality.NormDeformations.SlopeOrder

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
namespace Model
variable {M T : Model X K W n} {x : X} {v : ℂ} {F H : X × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

def Framed (M : Model X K W n) (F : X × ℂ → Bld K W n) (B : Pieces K W M.ι)
    (y : X × ℂ) : Prop := ∃ L, M.Has y F L ∧ B.Matches (M.D.move L) (F y)

def Sorted (M : Model X K W n) (x : X) (v : ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (c : E → X), c 0 = x ∧
    (∀ᶠ z in 𝓝 0, map c (𝓝 z) = 𝓝 (c z)) ∧ (M.pull c).Ordered 0 v

theorem prod_chart {E : Type} [TopologicalSpace E] {c : E → X} {z : E}
    (h : map c (𝓝 z) = 𝓝 (c z)) (t : ℂ) :
    map (fun a : E × ℂ => (c a.1,a.2)) (𝓝 (z,t)) = 𝓝 (c z,t) := by
  rw [nhds_prod_eq,nhds_prod_eq,← h]
  simpa only [map_id,id_eq] using (@prod_map_map_eq _ _ _ _ (𝓝 z) (𝓝 t) c id).symm

theorem Sorted.fixed (s : M.Sorted x v) (p : v ≠ 0)
    (h : ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → M.Fits z F) :
    ∃ B, ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → M.Framed F B z := by
  obtain ⟨E,d,nr,c,rfl,q,r⟩ := s
  let a := fun z : E × ℂ => (c z.1,z.2)
  have e : map a (𝓝 (0,v)) = 𝓝 (c 0,v) := prod_chart q.self_of_nhds v
  rw [← e,eventually_map] at h
  have l : ∀ᶠ z in 𝓝 ((0:E),v), map a (𝓝 z) = 𝓝 (a z) :=
    ((continuous_fst.tendsto ((0:E),v)).eventually q).mono fun z hz => prod_chart hz z.2
  have a₀ : ∀ᶠ z in 𝓝 ((0:E),v), ‖z.2‖ < ‖v‖ → (M.pull c).Fits z (F ∘ a) := by
    filter_upwards [h,l] with z hz lz iz
    obtain ⟨A,u⟩ := hz iz
    refine ⟨A,?_⟩
    unfold Has at u
    rw [← lz] at u
    exact eventually_map.mp u
  obtain ⟨B,b⟩ := r.fixed p a₀
  refine ⟨B,?_⟩
  rw [← e,eventually_map]
  filter_upwards [b,l] with z bz lz iz
  obtain ⟨A,u,g⟩ := bz iz
  refine ⟨A,?_,g⟩
  unfold Has
  rw [← lz]
  exact eventually_map.mpr u

theorem Sorted.matching (s : M.Sorted x v) (e : M.rep L (x,v) = M.rep J (x,v))
    (h : ∀ᶠ z in 𝓝 (x,v), Within v z.2 → M.rep L z = M.rep J z) :
    (M.D.move J).Matches (M.D.move L) (M.rep L (x,v)) := by
  obtain ⟨E,d,nr,c,rfl,q,r⟩ := s
  rw [← prod_chart q.self_of_nhds v,eventually_map] at h
  exact r.matches (L := L) (J := J) e h

theorem slice_eq (g : M.D.Ortho (M.N x))
    (f : ∀ᶠ t in 𝓝 v, Within v t → M.rep L (x,t) = M.rep J (x,t)) :
    M.rep L (x,v) = M.rep J (x,v) := by
  by_cases e : v = 0
  · exact f.self_of_nhds (.inr ⟨e,e⟩)
  have ne : (𝓝[ball 0 ‖v‖] v).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    have q := closure_ball (0:ℂ) (norm_ne_zero_iff.mpr e)
    exact q.symm ▸ (show v ∈ closedBall (0:ℂ) ‖v‖ from by simp))
  have k (A : W ≃ₗ[K] W) : NearNorm (fun t => M.rep A (x,t)) (𝓝[ball 0 ‖v‖] v)
      (M.rep A (x,v)) := by
    have r : M.Has (x,v) (M.rep A) A := .rfl
    exact fun ε he => ((r.flat g).near ε he).filter_mono nhdsWithin_le_nhds
  refine NearNorm.unique ((k L).congr ?_) (k J)
  filter_upwards [f.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht it
  exact ht (.inl (by simpa only [mem_ball,dist_zero_right] using it))

theorem Sorted.unique (s : M.Sorted x v) (g : M.Regular x) (a : M.Fits (x,v) F)
    (b : M.Fits (x,v) H) (e : ∀ᶠ z in 𝓝 (x,v), Within v z.2 → F z = H z) :
    F =ᶠ[𝓝 (x,v)] H := by
  obtain ⟨L,h⟩ := a
  obtain ⟨J,k⟩ := b
  have q : ∀ᶠ z in 𝓝 (x,v), Within v z.2 → M.rep L z = M.rep J z := by
    unfold Has at *
    filter_upwards [e,h,k] with z ez hz kz i
    rw [← hz,← kz,ez i]
  have u : ∀ᶠ y in 𝓝 x, M.rep L (y,v) = M.rep J (y,v) := by
    obtain ⟨U,hu,V,hv,d⟩ := mem_nhds_prod_iff.mp q
    filter_upwards [hu,g.2.1] with y hy gy
    exact slice_eq gy (mem_of_superset hv (fun t ht => d (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩)))
  refine h.agree k g ?_ ?_
  · unfold Has at h
    rw [h.eq_of_nhds]
    exact s.matching u.self_of_nhds q
  · have c : Tendsto (fun y => (y,v)) (𝓝 x) (𝓝 (x,v)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    unfold Has at *
    filter_upwards [u,c.eventually h,c.eventually k] with y uy hy ky
    exact hy.trans (uy.trans ky.symm)


theorem Sorted.extend (s : M.Sorted x v) (p : v ≠ 0)
    (m : ∀ᶠ y in 𝓝 x, M.Regular y)
    (h : ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → M.Fits z F) :
    ∃ G, ∀ᶠ z in 𝓝 (x,v), M.Fits z G ∧ (‖z.2‖ < ‖v‖ → G z = F z) := by
  obtain ⟨B,hB⟩ := s.fixed p h
  obtain ⟨U,u,V,w,d⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨r,rp,mr⟩ := Metric.mem_nhds_iff.mp w
  let S := ball v r ∩ ball 0 ‖v‖
  have cv : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
  have nv : v ∈ closure (ball (0:ℂ) ‖v‖) := by
    have q := closure_ball (0:ℂ) (norm_ne_zero_iff.mpr p)
    exact q.symm ▸ (show v ∈ closedBall (0:ℂ) ‖v‖ from by simp)
  obtain ⟨t,a,b⟩ := mem_closure_iff_nhds.mp nv _ (ball_mem_nhds v rp)
  have k (y : X) (hy : y ∈ U) (q : ℂ) (hq : q ∈ S) : M.Framed F B (y,q) :=
    d (show (y,q) ∈ U ×ˢ V from ⟨hy,mr hq.1⟩)
      (show ‖q‖ < ‖v‖ by simpa only [mem_ball,dist_zero_right] using hq.2)
  refine ⟨M.fromSlice F t B,?_⟩
  have l : (U ×ˢ ball v r) ∈ 𝓝 (x,v) := mem_nhds_prod_iff.mpr
    ⟨U,u,_,ball_mem_nhds _ rp,Subset.rfl⟩
  filter_upwards [l,(continuous_fst.tendsto (x,v)).eventually m] with z hz mz
  obtain ⟨A,ha,ga⟩ := k z.1 hz.1 t ⟨a,b⟩
  have flat (q : ℂ) (hq : q ∈ S) :
      FlatAt (fun u => F (z.1,u)) (fun i => M.w i z.1) q B := by
    obtain ⟨J,hj,gj⟩ := k z.1 hz.1 q hq
    exact (hj.flat mz.ortho).exchange gj
  exact ⟨ha.recover mz ga z.2,fun i =>
    FlatAt.on_convex cv flat (a := t) (b := z.2) ⟨a,b⟩ ⟨hz.2,by simpa only [mem_ball,dist_zero_right]⟩⟩

end Model

end Tilt
end SphereIntegrality
end
