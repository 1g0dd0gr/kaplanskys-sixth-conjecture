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
public import LeanK6.SphereIntegrality.FamiliesOfForms.FittedValues
public import LeanK6.SphereIntegrality.ComplexAnalysis.Detour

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

variable {s t u : E × ℂ}

theorem path (l : s ∈ Z.regular) (h : t ∈ Z.regular) :
    ∃ u, ‖u-s‖ ≤ ‖t-s‖ ∧ segment ℝ s u ⊆ Z.regular ∧ segment ℝ u t ⊆ Z.regular := by
  have g (w) (b : w ∈ Z.domain) : Hol (D.det ∘ Z.q) w :=
    (D.hol_det (inside_domain b).1).comp (shift_hol _ _)
  obtain ⟨u,m,n,o⟩ := detour Z.open_domain Z.convex_domain g l.1 l.2.1.2 h.1 h.2.1.2
  have k : {w ∈ Z.domain | (D.det ∘ Z.q) w ≠ 0} ⊆ Z.regular :=
    fun w b => ⟨b.1,⟨(inside_domain b.1).1,b.2⟩,shift_hol _ _⟩
  exact ⟨u,m,n.trans k,o.trans k⟩

theorem rim_point (Z : D.Cylinder p) :
    ∃ s ∈ Z.domain, Z.r < ‖s.2‖ := by
  obtain ⟨a,b,c⟩ := exists_between Z.lt
  have l : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_of_nonneg (Z.rp.trans b).le]
  exact ⟨(p,(a:ℂ)),⟨Z.center,mem_ball.mpr (by rwa [dist_zero_right,l])⟩,by simpa only [l]⟩

variable [FiniteDimensional ℂ E]

def lifted (Z : D.Cylinder p) (s : E × ℂ) :=
  ∀ᶠ y in 𝓝 s, PotentialAt A Z.q Z.values y

theorem lifted_frame {B : D.Frame Z.q} (a : B.U ⊆ Z.regular)
    (m : s ∈ B.U) (l : Z.lifted s) (n : t ∈ B.U) : Z.lifted t := by
  have d (i : B.ι) (w) (k : w ∈ B.U) :
      Z.values w (B.w i w) - B.f i w = Z.values s (B.w i s) - B.f i s := by
    have v (y) (h : y ∈ B.U) : Hol (fun z => Z.values z (B.w i z) - B.f i z -
        (Z.values s (B.w i s) - B.f i s)) y := by
      have f : Hol (B.f i) y := (B.op.eventually_mem h).mono
        fun _ d => (B.diff i _ d).differentiableAt
      exact ((hol_values (a h) (Frame.cont h i) (Frame.near h i)).sub f).sub (Hol.const _)
    exact sub_eq_zero.mp (Hol.ident (x := w) (f := fun z => Z.values z (B.w i z) - B.f i z - (Z.values s (B.w i s) - B.f i s)) B.cv v m k
      ((Frame.constant m l i).mono fun _ d => sub_eq_zero.mpr d))
  filter_upwards [B.op.eventually_mem n] with y b
  exact Frame.potential b fun i =>
    (B.op.eventually_mem b).mono fun _ c => (d i _ c).trans (d i _ b).symm

theorem lifted_near (m : s ∈ Z.regular) : ∀ᶠ y in 𝓝 s, Z.lifted y = Z.lifted s := by
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp (Z.open_regular.mem_nhds m)
  obtain ⟨B,u⟩ := frame_of_convex (D := D) (q := Z.q) isOpen_ball (convex_ball _ _)
    (h.trans inter_subset_right) (mem_ball_self p)
  have n : s ∈ B.U := by rw [u]; exact mem_ball_self p
  have a : B.U ⊆ Z.regular := by rwa [u]
  filter_upwards [B.op.eventually_mem n] with y t
  exact propext ⟨fun l => lifted_frame a t l n,fun l => lifted_frame a n l t⟩

theorem potential (m : s ∈ Z.regular) : PotentialAt A Z.q Z.values s := by
  obtain ⟨y,h,k⟩ := Z.rim_point
  obtain ⟨b,l⟩ := rim_potential h k
  obtain ⟨t,_,p,q⟩ := path b m
  have step {a d} (e : segment ℝ a d ⊆ Z.regular) : Z.lifted a = Z.lifted d :=
    spread (convex_segment a d).isPreconnected (fun _ u => lifted_near (e u))
      (left_mem_segment ..) (right_mem_segment ..)
  exact (show Z.lifted s from ((step p).trans (step q)).mp l).self_of_nhds

theorem transfer (m : segment ℝ s t ⊆ Z.regular)
    (a : Limited A Z.q Z.values s b) :
    Limited A Z.q Z.values t (b + Z.M * ‖t-s‖) := by
  have k : segment ℝ s t ⊆ D.locus Z.q := m.trans inter_subset_right
  intro w e
  rw [← carry_eq k (fun _ h => potential (m h)) e]
  exact carry_bound k e a (fun _ h => (inside_domain (m h).1).2)

theorem growth (l : s ∈ Z.regular) (h : t ∈ Z.regular) (a : Limited A Z.q Z.values s b) :
    Limited A Z.q Z.values t (b + (3*Z.M) * ‖t-s‖) := by
  obtain ⟨u,m,n,o⟩ := path l h
  have d : ‖t-u‖ ≤ 2*‖t-s‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    rw [← dist_eq_norm,← dist_eq_norm] at m
    exact (dist_triangle_right t u s).trans (by linarith)
  intro w k
  apply (transfer o (transfer n a) w k).trans
  nlinarith [mul_le_mul_of_nonneg_left d Z.mp.le,mul_le_mul_of_nonneg_left m Z.mp.le]

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
