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
public import LeanK6.SphereIntegrality.FamiliesOfForms.CentralDisc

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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Data A} {q : F → E} {s t u : F} {V : Set F}

namespace Data
variable {H J : FieldValues F E} {B : D.Frame q}

def Aligned (D : Data A) (q : F → E) (H : FieldValues F E) (s : F) :=
  s ∈ D.locus q ∧ PotentialAt A q H s

def Limited (A : FormFamily E) (q : F → E) (H : FieldValues F E) (s : F) (C : ℝ) :=
  ∀ w ∈ A.support (q s), ‖H s w‖ ≤ C

theorem limited_near [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {C C' : ℝ}
    (h : D.Aligned q H s) (l : Limited A q H s C) (p : C < C') :
    ∀ᶠ y in 𝓝 s, Limited A q H y C' := by
  obtain ⟨B,m⟩ := frame_at h.1
  have a (i : B.ι) : ∀ᶠ y in 𝓝 s, ‖H y (B.w i y)‖ ≤ C' :=
    ((Frame.dg m h.2 i).continuousAt.norm.eventually (gt_mem_nhds
      ((l _ (Frame.has m i)).trans_lt p))).mono fun _ t => le_of_lt t
  filter_upwards [B.op.eventually_mem m,eventually_all.mpr a] with y b c w r
  obtain ⟨i,rfl⟩ := Frame.index b r
  exact c i

structure Cylinder (D : Data A) (p : E) where
  v : E
  H : FieldValues (E × ℂ) E
  r : ℝ
  δ : ℝ
  M : ℝ
  C : ℝ
  rp : 0 < r
  dp : 0 < δ
  mp : 0 < M
  cp : 0 < C
  inside : ∀ x ∈ ball p δ, ∀ t : ℂ, ‖t‖ ≤ 5*r →
    shift v (x,t) ∈ D.U ∧ Tight A (shift v) M (x,t)
  axis : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 5*r →
    ∀ᶠ y in 𝓝 (p,t), D.Aligned (shift v) H y ∧ Limited A (shift v) H y (C*‖t‖)
  rim : ∀ x ∈ ball p δ, ∀ t : ℂ, r ≤ ‖t‖ → ‖t‖ ≤ 5*r →
    (∀ᶠ y in 𝓝 (x,t), D.Aligned (shift v) H y) ∧ Limited A (shift v) H (x,t) (C*(5*r))

variable [FiniteDimensional ℂ E]

theorem cylinder (m : p ∈ D.U) : Nonempty (D.Cylinder p) := by
  obtain ⟨v,t⟩ := direction m
  obtain ⟨C,b,h⟩ := seed_near m t
  let q := shift v
  let H := D.seed p v
  have a : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ᶠ y in 𝓝 (p,t),
      D.Aligned q H y ∧ Limited A q H y ((C+1)*‖t‖) := by
    filter_upwards [h,self_mem_nhdsWithin] with t l n
    exact l.1.and (limited_near (D := D) (H := H) (q := q) l.1.self_of_nhds l.2
      (mul_lt_mul_of_pos_right (lt_add_one _) (norm_pos_iff.mpr n)))
  have e : q (p,0) ∈ D.U := by rwa [show q (p,0) = p from shift_zero _ _]
  obtain ⟨M,u,k⟩ := tight_near (shift_hol v (p,0)) (D.sub e)
  have w : ∀ᶠ y in 𝓝 (p,(0:ℂ)), q y ∈ D.U ∧ Tight A q M y :=
    ((shift_hol v _).cont.eventually (D.op.eventually_mem e)).and k
  have j := (central_hol p 0).cont.eventually w.eventually_nhds
  obtain ⟨R,f,g⟩ := nhds_basis_closedBall.mem_iff.mp (j.and (eventually_nhdsWithin_iff.mp a))
  let r := R/5
  have rp : 0 < r := by unfold r; positivity
  have z (t : ℂ) (l : ‖t‖ ≤ 5*r) : t ∈ closedBall (0:ℂ) R :=
    mem_closedBall.mpr (by rw [dist_zero_right]; unfold r at l; linarith)
  have i : ∀ᶠ x in 𝓝 p, ∀ t ∈ closedBall (0:ℂ) R, q (x,t) ∈ D.U ∧ Tight A q M (x,t) :=
    (isCompact_closedBall (0:ℂ) R).eventually_forall_of_forall_eventually
      (P := fun x t => q (x,t) ∈ D.U ∧ Tight A q M (x,t)) fun _ l => (g l).1
  have d : ∀ᶠ x in 𝓝 p, ∀ t ∈ closedBall (0:ℂ) R \ ball 0 r,
      (∀ᶠ y in 𝓝 (x,t), D.Aligned q H y) ∧ Limited A q H (x,t) ((C+1)*(5*r)) := by
    apply ((isCompact_closedBall (0:ℂ) R).diff isOpen_ball).eventually_forall_of_forall_eventually
      (P := fun x t => (∀ᶠ y in 𝓝 (x,t), D.Aligned q H y) ∧ Limited A q H (x,t) ((C+1)*(5*r)))
    intro s l
    have ne : s ≠ 0 := fun e => l.2 (e.symm ▸ mem_ball_self rp)
    have c := (g l.1).2 ne
    have sr : ‖s‖ ≤ 5*r := by
      have y := mem_closedBall.mp l.1
      rw [dist_zero_right] at y
      unfold r
      linarith
    filter_upwards [c.eventually_nhds,c] with y m n
    exact ⟨m.mono fun _ t => t.1,fun _ w => (n.2 _ w).trans
      (mul_le_mul_of_nonneg_left sr (by positivity))⟩
  obtain ⟨δ,pd,l⟩ := Metric.eventually_nhds_iff_ball.mp (i.and d)
  refine ⟨v,H,r,δ,M,C+1,rp,pd,u,by positivity,fun _ m t k => (l _ m).1 t (z t k),
    fun t n k => (g (z t k)).2 n,?_⟩
  intro x m s a b
  exact (l _ m).2 s ⟨z s b,by simpa [mem_ball] using a⟩

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
