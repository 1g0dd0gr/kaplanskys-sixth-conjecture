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
public import LeanK6.SphereIntegrality.NormDeformations.Recover
public import LeanK6.SphereIntegrality.NormDeformations.Tangent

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
open Set HarmonicMaps Metric Pieces
namespace Model
variable {K W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W] {n : ℕ}
    {M : Model E K W n} {x : E} {v : ℂ} {F : E × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

def Ordered (M : Model E K W n) (x : E) (v : ℂ) : Prop :=
  ∃ (s : M.ι → ℝ) (ε : ℝ), Function.Injective s ∧ Gap s ε ∧
    ∃ e : E × ℂ, ⟪v,e.2⟫ = 0 ∧ (v = 0 → e.2 = 0) ∧
    ∃ V : Set (E × ℂ), IsOpen V ∧ e ∈ V ∧ ∃ U ∈ 𝓝 (x,v),
    (∀ y ∈ U, M.D.Ortho (M.val y)) ∧ ∀ y ∈ U, ∀ z ∈ U, ∀ t : ℝ, 0 < t →
      ∀ d ∈ V, z-y = t • d → M.D.InBand s ε t (M.val y) (M.val z)

theorem Ordered.matches (m : M.Ordered x v) (e : M.rep L (x,v) = M.rep J (x,v))
    (f : ∀ᶠ z in 𝓝 (x,v), Within v z.2 → M.rep L z = M.rep J z) :
    (M.D.move J).Matches (M.D.move L) (M.rep L (x,v)) := by
  obtain ⟨s,ε,i,g,d,t,k,V,o,hd,U,u,h,b⟩ := m
  obtain ⟨a,⟨au,ac⟩,a',⟨bu,bc⟩,av,bv,⟨r,rp,y,yv,ya⟩,⟨l,lp,z,zv,zb⟩⟩ :=
    two_ends (inter_mem u f) (o.mem_nhds hd) t k
  have ea : M.rep L a = M.rep J a := ac av
  have eb : M.rep L a' = M.rep J a' := bc bv
  have xu := mem_of_mem_nhds u
  have ba := b a au _ xu _ rp y yv ya
  have bb := b _ xu _ bu _ lp z zv zb
  refine test_matches i g rp lp ?_ ((h _ xu).push L) ((h a au).push L)
    ((h a' bu).push L) ?_ ?_ (ba.push L) (bb.push L)
  · rw [e]; exact (h _ xu).push J
  · change (M.D.move J).InBand s ε r (M.rep L a) (M.rep L (x,v))
    rw [ea,e]; exact ba.push J
  · change (M.D.move J).InBand s ε l (M.rep L (x,v)) (M.rep L a')
    rw [e,eb]; exact bb.push J

def AlignedAt (M : Model E K W n) (F : E × ℂ → Bld K W n) (B : Pieces K W M.ι)
    (y : E × ℂ) : Prop := ∃ L, M.Has y F L ∧ B.Matches (M.D.move L) (F y)

theorem Ordered.fixed (m : M.Ordered x v) (p : v ≠ 0)
    (f : ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → M.Fits z F) :
    ∃ B, ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → M.AlignedAt F B z := by
  classical
  obtain ⟨s,ε,i,g,d,t,k,V,o,hd,U,u,h,b⟩ := m
  obtain ⟨r,pr,mr⟩ := Metric.mem_nhds_iff.mp (inter_mem u f)
  let T := ball (x,v) r
  let S := T ∩ {z : E × ℂ | ‖z.2‖ < ‖v‖}
  have cv : Convex ℝ S := by
    have a := (convex_ball (0:ℂ) ‖v‖).linear_preimage (LinearMap.snd ℝ E ℂ)
    apply (convex_ball _ _).inter
    simpa only [preimage,mem_ball,LinearMap.snd_apply,dist_zero_right] using a
  have fit (z : E × ℂ) (hz : z ∈ S) : ∃ L, M.Has z F L := (mr hz.1).2 hz.2
  choose! A ha using fit
  let P := fun z => M.D.move (A z)
  have reg (z : E × ℂ) (hz : z ∈ S) : AlongSector F P s ε V z := by
    have q := ha z hz
    have nh := isOpen_ball.mem_nhds hz.1
    unfold Has at q
    refine ⟨_,inter_mem nh q,fun y hy => ?_,fun y hy w hw l pl a va la => ?_⟩
    · rw [show F y = M.rep (A z) y from hy.2]
      exact (h y (mr hy.1).1).push _
    · rw [show F y = M.rep (A z) y from hy.2,show F w = M.rep (A z) w from hw.2]
      exact (b y (mr hy.1).1 w (mr hw.1).1 _ pl a va la).push _
  have mt : T ∈ 𝓝 (x,v) := ball_mem_nhds _ pr
  obtain ⟨a,ma,c,mc,av,cv',ad,dc⟩ := two_ends mt (o.mem_nhds hd) t k
  have as' : a ∈ S := ⟨ma,av.resolve_right fun e => p e.1⟩
  have cs : c ∈ S := ⟨mc,cv'.resolve_right fun e => p e.1⟩
  obtain ⟨B,hB⟩ := AlongSector.fixed i g cv reg as' cs o (within_close mt p) ad dc
  refine ⟨B,?_⟩
  filter_upwards [mt,hB] with z mz bz iz
  exact ⟨A z,ha z ⟨mz,iz⟩,bz ⟨mz,iz⟩⟩

end Model

end Tilt
end SphereIntegrality
end
