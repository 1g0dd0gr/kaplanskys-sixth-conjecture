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
public import LeanK6.SphereIntegrality.NormDeformations.Solve
public import LeanK6.SphereIntegrality.NormDeformations.Support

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
variable {K W E : Type} [NormedAddCommGroup E]
    [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W] {n : ℕ}
    {M : Model E K W n} {x : E} {v : ℂ} {F : E × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

def Speeds (M : Model E K W n) (x : E) (v : ℂ) (d : M.ι → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i u, u ∈ M.D.space i → u ≠ 0 →
    |logN (M.val (y,v)) u - logN (M.val (x,v)) u| ≤ (d i + ε)*dist y x

theorem Has.support (h : M.Has (x,v) F L) (g : M.D.Ortho (M.N x))
    {A : Set ℂ} (a : ∀ t ∈ A, F (x,t) = M.rep L (x,t))
    {u : W} (hu : u ≠ 0) {i : M.ι}
    (e : (F (x,v)).val ((M.D.move L).atIndex i u) = (F (x,v)).val u) :
    Supports (fun t => (F (x,t)).val) v A (M.w i x) u := by
  intro t ht
  have ne := active_ne hu e
  have k : (M.D.move L).Ortho (F (x,t)) := by
    rw [a t ht]; exact (ortho g t).push L
  have s : (M.D.move L).Shifts (F (x,v)) (F (x,t)) (fun j => ⟪t-v,M.w j x⟫) := by
    unfold Has at h
    rw [h.eq_of_nhds,a t ht]
    exact (shifts g v t).push L
  have d := s.log ((M.D.move L).mem i u) ne
  have r : logN (F (x,v)) ((M.D.move L).atIndex i u) = logN (F (x,v)) u := congrArg Real.log e
  rw [r] at d
  exact d.ge.trans (logN_mono _ ne (k i _))

theorem Has.upper (h : M.Has (x,v) F L) (g : M.Regular x)
    {d : M.ι → ℝ} (e : M.Speeds x v d) :
    Upper (fun y t => (F (y,t)).val) x v M.w d := by
  refine ⟨g.2.2,fun ε p => ?_⟩
  obtain ⟨U,hu,A,ha,k⟩ := mem_nhds_prod_iff.mp h
  have f (z : E) (hz : z ∈ U) (t : ℂ) (ht : t ∈ A) : F (z,t) = M.rep L (z,t) :=
    k (show (z,t) ∈ U ×ˢ A from ⟨hz,ht⟩)
  have ox := (h.flat g.ortho).ortho
  have nx : ∀ᶠ y in 𝓝 x, M.Has (y,v) F L :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (eventually_eventually_nhds.mpr h)
  refine ⟨A,ha,?_⟩
  filter_upwards [hu,nx,g.2.1,e ε p] with y hy ny oy by' u ne
  have o := (ny.flat oy).ortho
  have cmp (i : M.ι) (w : W) (hw : w ∈ (M.D.move L).space i) (nw : w ≠ 0) :
      |logN (F (y,v)) w - logN (F (x,v)) w| ≤ (d i + ε) * dist y x := by
    obtain ⟨a,rfl⟩ := L.surjective w
    unfold Has at ny h
    rw [ny.eq_of_nhds,h.eq_of_nhds,rep,rep,push_log,push_log]
    exact by' i a ((M.D.move_mem L _ _).mp hw) (by intro q; rw [q,map_zero] at nw; contradiction)
  change ∃ i, |logN (F (y,v)) u - logN (F (x,v)) u| ≤ _ ∧ _
  rcases le_total (logN (F (x,v)) u) (logN (F (y,v)) u) with lt|lt
  · obtain ⟨i,r⟩ := o.peak ne
    refine ⟨i,?_,.inl (ny.support oy (f y hy) ne r)⟩
    have q := active_ne ne r
    have a : logN (F (y,v)) ((M.D.move L).atIndex i u) = logN (F (y,v)) u := congrArg Real.log r
    rw [abs_of_nonneg (sub_nonneg.mpr lt)]
    linarith only [a,logN_mono _ q (ox i u),(abs_le.mp (cmp i _ ((M.D.move L).mem _ _) q)).2]
  · obtain ⟨i,r⟩ := ox.peak ne
    refine ⟨i,?_,.inr (h.support g.ortho (f x (mem_of_mem_nhds hu)) ne r)⟩
    have q := active_ne ne r
    have a : logN (F (x,v)) ((M.D.move L).atIndex i u) = logN (F (x,v)) u := congrArg Real.log r
    rw [abs_of_nonpos (sub_nonpos.mpr lt)]
    linarith only [a,logN_mono _ q (o i u),(abs_le.mp (cmp i _ ((M.D.move L).mem _ _) q)).1]


def Tuned (M : Model E K W n) (x : E) (P R B θ : ℝ) : Prop :=
  ∀ v, ‖v‖ ≤ R → ∃ d, M.Speeds x v d ∧
    (v = 0 → ∀ i, d i ≤ B) ∧
    (∀ r, v = focus P r → ∀ i, M.w i x = phase P r → d i ≤ θ*B)

theorem Tuned.fitted {P R B θ : ℝ} (t : M.Tuned x P R B θ) (g : M.Regular x)
    (f : ∀ v, ‖v‖ ≤ R → M.Fits (x,v) F) :
    Fitted (fun y v => (F (y,v)).val) x P R B θ := by
  intro v hv
  obtain ⟨d,u,a,b⟩ := t v hv
  obtain ⟨A,h⟩ := f v hv
  exact ⟨M.ι,inferInstance,M.w,d,h.upper g u,a,b⟩

theorem has_label {R : ℝ} (r : 0 < R) (f : M.Fits (x,0) F)
    (h : M.D.Ortho (M.N x)) (u : W) (ne : u ≠ 0) (q : ℂ)
    (line : Straight (fun v => (F (x,v)).val) R q u) :
    ∃ i, M.w i x = q := by
  obtain ⟨A,k⟩ := f
  have g := k.flat h
  obtain ⟨i,hi⟩ := g.ortho.peak ne
  refine ⟨i,?_⟩
  by_contra e
  obtain ⟨t,m,a,b⟩ := separates (by simpa using r : ‖(0:ℂ)‖ < R) (g.support ne hi) e
  change logN (F (x,0)) u + ⟪t-0,M.w i x⟫ ≤ logN (F (x,t)) u at m
  have l : logN (F (x,t)) u = logN (F (x,0)) u + ⟪t,q⟫ := line t a.le
  rw [sub_zero,inner_sub_right] at b
  rw [sub_zero] at m
  linarith

variable [NormedSpace ℝ E]

def Lifted (M : Model E K W n) (x : E) (P : ℝ) : Prop :=
  ∃ f : M.ι → E → ℝ, (∀ i, DifferentiableAt ℝ (f i) x) ∧
    ∀ᶠ y in 𝓝 x, ∀ i, M.w i y = phase P (f i y)

theorem Lifted.label {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K']
    {M' : Model E K' (Polar.Vec n K') n} {P R : ℝ} {Q : E → Polar n K'}
    {G : E × ℂ → Bld K' (Polar.Vec n K') n}
    (e : M'.Lifted x P) (p : 0 < P) (r : 0 < R) (g : M'.Regular x)
    (f : ∀ᶠ y in 𝓝 x, M'.Fits (y,0) G)
    (l : ∀ y, (Q y).Represents P R (fun v => (G (y,v)).val)) : Labeled Q x P := by
  obtain ⟨b,d,w⟩ := e
  refine ⟨M'.ι,inferInstance,b,d,?_⟩
  filter_upwards [w,f,g.2.1] with y wy fy hy j
  obtain ⟨i,h⟩ := has_label r fy hy _ ((Q y).b.ne_zero j) _ ((l y).line r.le j)
  exact ⟨i,cong_of_phase_eq p ((wy i).symm.trans h)⟩

end Model

end Tilt
end SphereIntegrality
end
