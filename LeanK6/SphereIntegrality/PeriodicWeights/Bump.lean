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
public import LeanK6.SphereIntegrality.NormDeformations.Transition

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}

structure Bump (D : ClosedHermitianForm Γ X) extends Cut D where
  carrier : Set X
  comp : let _ := D.top
         IsCompact carrier
  van : ∀ x, x ∉ carrier → val x = 0

open scoped Classical
namespace Bump
open Chart Cut
variable {p x : X}

theorem outside (b : Bump D) (h : x ∉ b.carrier) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, b.val y = 0 := by
  let _ := D.top
  let _ := D.t2
  exact mem_of_superset (b.comp.isClosed.isOpen_compl.mem_nhds h) b.van

theorem off_grad (b : Bump D) (h : x ∉ b.carrier) : b.grad x = 0 :=
  b.off (b.outside h)

theorem local_deriv [∀ u, Subsingleton (D.chart u).G] {z : D.E} (k : z ∈ ball 0 (D.r p))
    {f : X → ℝ} {F : D.E → ℝ} {d : Covec D.E} (h : HasStrictFDerivAt F d z) :
    let _ := D.top
    (∀ᶠ y in 𝓝 (D.c p z), f y = F (back D p y)) →
    Deriv D f (d.comp (diff D p 1 (D.c p z) 0)) (D.c p z) := by
  let _ := D.top
  dsimp only
  intro e
  have a := (laws (g := 1) k (mem_ball_self (D.pos (D.c p z))) (by rw [one_smul,D.centre])).2.2.1
  have m : HasStrictFDerivAt F d (Chart.change D p 1 (D.c p z) 0) := by
    rw [change_at k (by rw [one_smul,D.centre])]; exact h
  apply (m.comp _ a).congr_of_eventuallyEq
  rw [← center D (D.c p z),eventually_map] at e
  filter_upwards [e] with y hy
  simp only [Function.comp_apply,hy,Chart.change,one_smul]

theorem exists_slow (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) {τ : ℝ} (a : 0 < τ) (Q : X → Prop) :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, Q y) →
    ∃ b : Bump D, (∀ᶠ y in 𝓝 p, b.val y = 1) ∧ (∀ y ∈ b.carrier, Q y) ∧
      ∀ y, ‖b.grad y‖ * ‖back D p y‖ ≤ τ := by
  let _ := D.top
  let _ := D.t2
  let _ : ProperSpace D.E := FiniteDimensional.proper ℂ _
  dsimp only
  intro h
  rw [← center D p,eventually_map] at h
  obtain ⟨R,r,w⟩ := Metric.mem_nhds_iff.mp ((bounds D p).and h)
  let L := D.c p '' closedBall 0 (R/2)
  have c := closedBall_subset_ball (half_lt_self r) (x := (0:D.E))
  have l : IsCompact L := (isCompact_closedBall _ _).image_of_continuousOn
    ((D.cont p).mono (fun z hz => (w (c hz)).1.1))
  let t := τ/(2*B)
  have b := Bpos
  have m : 0 < t := by unfold t; positivity
  let f (x : X) := if D.c p (back D p x) = x then radial (R/2) t (back D p x) else 0
  have f0 (x) (hx : x ∉ L) : f x = 0 := by
    unfold f
    split
    next e =>
      apply radial_low (half_pos r) m
      by_contra! q
      exact hx ⟨_,mem_closedBall.mpr (by rw [dist_zero_right];exact q.le),e⟩
    rfl
  have g (x) : ∃ d : Covec D.E, Deriv D f d x ∧ ‖d‖ * ‖back D p x‖ ≤ τ := by
    by_cases e : x ∈ L
    · obtain ⟨z,k,rfl⟩ := e
      have k' := (w (c k)).1
      obtain ⟨d,u,v⟩ := radial_deriv (R/2) m z
      refine ⟨_,local_deriv k'.1 u ?_,?_⟩
      · filter_upwards [back_near k'.1] with y h
        simp only [f,h.2,ite_true]
      rw [back_c k'.1]
      refine (mul_le_mul_of_nonneg_right ((d.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left k'.2.2.2 (norm_nonneg _))) (norm_nonneg _)).trans ?_
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      unfold t; field_simp
    have z : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] f :=
      mem_of_superset (l.isClosed.isOpen_compl.mem_nhds e) (fun y hy => (f0 _ hy).symm)
    exact ⟨0,(Deriv.const D x 0).congr z,by simpa using a.le⟩
  choose d hd hd' using g
  have u (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    unfold f; split
    · exact radial_range _ _ _
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨⟨⟨⟨f,d,hd⟩,fun x => (u x).1,fun x => (u x).2⟩,L,l,f0⟩,?_,?_,hd'⟩
  · filter_upwards [back_center D p,(tendsto_back D p).eventually (radial_one (R/2) m)] with y k e
    rw [show f y = _ from ite_eq_left k.2]
    exact e
  rintro _ ⟨z,hz,rfl⟩
  exact (w (c hz)).2

theorem compact_nhds (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) :
    let _ := D.top
    ∃ L : Set X, IsCompact L ∧ L ∈ 𝓝 p := by
  let _ := D.top
  obtain ⟨b,h,_⟩ := exists_slow D p one_pos (fun _ => True) (.of_forall fun _ => trivial)
  refine ⟨b.carrier,b.comp,?_⟩
  filter_upwards [h] with y e
  exact by_contra fun n => one_ne_zero (e.symm.trans (b.van y n))

end Bump

end Tilt
end SphereIntegrality
end
