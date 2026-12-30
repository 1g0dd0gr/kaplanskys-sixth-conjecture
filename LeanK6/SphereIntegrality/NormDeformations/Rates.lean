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
public import LeanK6.SphereIntegrality.NormDeformations.Arrows
public import LeanK6.SphereIntegrality.NormDeformations.Marks

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Metric LeanK6.PeriodMaps.Harmonic HarmonicMaps
attribute [local instance] InnerProductSpace.complexToReal

namespace Tilt
variable {Γ X K : Type} [Group Γ] [MulAction Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p : X → Fin n → ℝ} {B : X → IsoMat n K} {θ : ℕ → ℝ}
    {D₀ : Elliptic.ClosedHermitianForm Γ X} {A : Γ →* Sq n K}

structure Rates (D₀ : Elliptic.ClosedHermitianForm Γ X) (A : Γ →* Sq n K)
    (θ : ℕ → ℝ) (m : ℕ → Marks X K n) : Prop where
  pos : ∀ i, 0 ≤ θ i
  aligned : ∀ i j, Aligned (m i).p (m i).B (m j).p (m j).B
  action : ∀ g x i, (m i).TwoWay i (θ i) (g • x) x 0 (A.toHomUnits g)
  localCost : ∀ x, ∃ r : ℝ, 0 < r ∧ r ≤ D₀.r x ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    ∀ z ∈ ball (0 : D₀.E) r, ∀ᶠ w in 𝓝 z,
      (m i).TwoWay i (θ i) (D₀.c x z) (D₀.c x w) (C * dist w z) 1

def Marks.motion (m : ℕ → Marks X K n) (A : Γ →* Sq n K) :
    Germ.Motion Γ X (IsoMat n (Series K)) where
  val g x i := (m i).send (g • x) x (A.toHomUnits g)
  one x i := by rw [one_smul,map_one,Marks.send_one]

namespace Rates
variable {m : ℕ → Marks X K n} (h : Rates D₀ A θ m)
include h

omit [IsUltrametricDist K] in
theorem small (i : ℕ) (x : X) :
    let _ := D₀.top
    ∀ᶠ y in 𝓝 x, (m i).Rate i (θ i) x y 1 1 := by
  let _ := D₀.top
  obtain ⟨r,hr,_,C,_,e⟩ := h.localCost x
  have near := e i 0 (mem_ball_self hr)
  rw [D₀.centre] at near
  have con : Continuous (fun w : D₀.E => C * dist w 0) := by fun_prop
  have lt : ∀ᶠ w : D₀.E in 𝓝 0, C * dist w 0 < 1 :=
    (con.tendsto 0).eventually (gt_mem_nhds (by simp))
  obtain ⟨V,hv,o,k⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0:D₀.E) (D₀.pos x)) (near.and lt))
  have openV := D₀.image x V (fun _ t => (hv t).1) o
  filter_upwards [openV.mem_nhds ⟨0,k,D₀.centre x⟩] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact (hv hw).2.1.1.mono (h.pos i) (hv hw).2.2.le

theorem lift : Lifted θ (m 0).p (m 0).B A (Marks.motion m A) := by
  refine ⟨fun g x i => (m i).send_value _ _ (A.toHomUnits g),fun g x i => ?_,?_⟩
  · exact (h.aligned i 0).range (h.aligned 0 i)
      ((h.action g x i).range (by positivity) (by rw [mul_zero]))
  · intro g f x i
    have e := h.action g (f • x) i
    rw [← mul_smul] at e
    unfold Marks.motion
    simp only [← mul_smul]
    exact (h.aligned i 0).error (h.aligned 0 i)
      (Marks.product e.1 (h.action f x i).1 (h.action (g*f) x i).1 (map_mul _ _ _).symm)

theorem arrows : Nonempty (Infinitesimal D₀ A (m 0).p (m 0).B θ (Marks.motion m A)) := by
  refine ⟨fun i x y => (m i).send x y 1,fun i x => Marks.send_one _ x,?_,?_,?_⟩
  · intro top i x
    filter_upwards [(h.small i x).eventually_nhds] with y hy
    filter_upwards [h.small i y,hy] with z yz xz
    exact (h.aligned i 0).error (h.aligned 0 i) (Marks.law hy.self_of_nhds yz xz)
  · intro top g i x
    filter_upwards [h.small i x,((D₀.smul_cont g).tendsto x).eventually (h.small i (g • x))]
      with y xy xy'
    exact (h.aligned i 0).error (h.aligned 0 i)
      (Marks.commute (h.action g x i) (h.action g y i) xy xy' (by positivity))
  · intro x
    obtain ⟨r,hr,s,C,hc,e⟩ := h.localCost x
    refine ⟨r,hr,s,C,hc,fun i z hz => ?_⟩
    filter_upwards [e i z hz] with w hw
    exact (h.aligned i 0).reach (h.aligned 0 i)
      (hw.reach (by positivity) (mul_nonneg (h.pos i) (mul_nonneg hc dist_nonneg)))

theorem tilts [Nonempty X] (lim : Tendsto θ atTop (𝓝 0)) (cov : Covered D₀) :
    HasTilts A ∅ := by
  obtain ⟨H⟩ := h.arrows
  exact H.tilts h.lift h.pos lim cov

end Rates
end Tilt
end SphereIntegrality
end
