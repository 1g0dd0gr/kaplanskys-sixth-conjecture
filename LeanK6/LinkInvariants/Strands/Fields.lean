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

public import LeanK6.LinkInvariants.Strands.Connect

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

open Spatial Regularization StereoChange Framing
variable [Finite C] {v w z : C → Fin n → E3} {L : SphereLink C} {F G : SphereFraming L}
    {h : L.Avoids S} {δ ρ : ℝ}

section
variable [NeZero n]

theorem canonical_round (a : FramedRounding v w ε) (p : S.Positive) (col : C → D) :
    canonical (classOf (liftFrame S a.frame) col) =
      a.polygon.link col (Slabs.countTurns v w) := by
  symm
  apply Computes.eq
  refine ⟨S,lift_avoids S _,p,?_⟩
  unfold InChart
  rw [show ((liftLink S a.toRounding.link).project S (lift_avoids S _)).curve =
    a.toRounding.link.curve from funext (lift_project S _),
    show ((liftFrame S a.frame).project S (lift_avoids S _)).vector = a.frame.vector
      from funext (lift_project_vector S _)]
  exact rounded_calculates a col

theorem equal_round (a : FramedRounding v w ε) (b : FramedRounding v z ε)
    (p : S.Positive) (e : canonical (classOf (liftFrame S a.frame) id) =
      canonical (classOf (liftFrame S b.frame) id)) :
    classOf (liftFrame S a.frame) id = classOf (liftFrame S b.frame) id := by
  rw [canonical_round a p,canonical_round b p] at e
  have m := a.polygon.component_injective e
  apply frame_eq
  intro c
  apply (fieldHomotopy_iff (a.compatible c).direction
    (a.compatible c).transverse (b.compatible c).transverse).mpr
  rw [(a.compatible c).correction_eq,(b.compatible c).correction_eq]
  exact congrFun m c

theorem rep_canonical [TopologicalSpace C] (a : Representative F S h δ v w ε)
    (p : S.Positive) (col : C → D) :
    canonical (classOf F col) = a.polygon.link col (Slabs.countTurns v w) := by
  rw [rep_eq a,canonical_round a.toFramedRounding p]

end

theorem pair_samples [TopologicalSpace C] [DiscreteTopology C]
    (F G : SphereFraming L) (h : L.Avoids S) (p : S.Positive) :
    ∃ (n : ℕ) (_ : NeZero n) (v w z : C → Fin n → E3) (ε δ ρ : ℝ),
      Representative F S h δ v w ε ∧ Representative G S h ρ v z ε := by
  obtain ⟨δ,_,a⟩ := chart_representatives F S h p
  obtain ⟨ρ,_,b⟩ := chart_representatives G S h p
  obtain ⟨n,m,g,r⟩ := (a.and (b.and (eventually_gt_atTop 0))).exists
  let : NeZero n := ⟨r.ne'⟩
  obtain ⟨v,u,t⟩ := exists_regular_nearby (L.project S h).curve n
  let w (F : SphereFraming L) (i : C) := samplesFin ((F.project S h).vector i) n
  obtain ⟨ε,q,z⟩ := ((m v (w F) u t (fun _ => samplesFin_nearby _ _)).and
    (g v (w G) u t (fun _ => samplesFin_nearby _ _))).exists
  exact ⟨n,inferInstance,v,w F,w G,ε,δ,ρ,q,z⟩

theorem same_core (F G : SphereFraming L)
    (e : canonical (classOf F id) = canonical (classOf G id)) :
    classOf F id = classOf G id := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  obtain ⟨S,p,h⟩ := L.exists_positive_chart
  obtain ⟨_,_,_,_,_,_,_,_,q,z⟩ := pair_samples F G h p
  rw [rep_eq q,rep_eq z] at e ⊢
  exact equal_round q.toFramedRounding z.toFramedRounding p e

end LeanK6.Divisibility.Strands
end

