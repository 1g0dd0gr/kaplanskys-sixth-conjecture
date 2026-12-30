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

public import LeanK6.LinkInvariants.Strands.Polygons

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

open Spatial Regularization
variable [NeZero n] {v w : C → Fin n → E3}

theorem directed_of_family [TopologicalSpace I] {F G : I → C → ℝ → E3}
    (h : Family F G) : RegularFamily F := by
  refine ⟨fun c => ?_,h.core,h.embeds,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨_,a⟩ := h.near y.1
    rw [ContinuousAt,nhds_prod_eq]
    exact a.pos c y.2
  intro i c t
  obtain ⟨L,a⟩ := h.near i
  obtain ⟨s,u,b,p⟩ := a.chart c t
  refine ⟨L c t (G i c t),s,u,b,?_⟩
  have v : Tendsto (fun x => (x,G i c t)) (𝓝 i) (𝓝 i ×ˢ 𝓝 (G i c t)) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact (v.eventually p).mono fun _ r => r.2.2

variable [Finite C]

theorem net_rounded (q : FramedRounding v w ε) (S : Stereo) (col : C → D) :
    models S (net v col) = kind S q.toRounding.link col := by
  have a := directed_of_family (LinkLimit.constant_family (rounded_admissible q))
  have b : StraightOut (fun c => polygonFin (v c)) := by
    intro c s
    obtain ⟨j,t,u,r,m⟩ := arc_starts q.polygon.embedded c s
    exact ⟨_,(m _).mpr ⟨1,one_pos,one_smul _ _⟩⟩
  rw [← polygon_marks q.polygon.embedded,of_marks a b,← smooth_meaning]
  let : PreconnectedSpace (Icc (0:ℝ) ε) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let : LocallyPathConnectedSpace (Icc (0:ℝ) ε) := (convex_Icc (0:ℝ) ε).locallyPathConnectedSpace
  have d := q.width.1.le
  have y := (directed_of_family (entire_rounding q)).eq S col
    ⟨0,left_mem_Icc.mpr d⟩ ⟨ε,right_mem_Icc.mpr d⟩
  simp only [curve_zero] at y
  exact y

theorem rep_eq [TopologicalSpace C] {L : SphereLink C} {F : SphereFraming L}
    {h : L.Avoids S} {δ : ℝ} (q : Representative F S h δ v w ε) (col : C → D) :
    classOf F col = classOf (liftFrame S q.toFramedRounding.frame) col := by
  refine (motion_class (motion q) col).trans ((return_class q.frame q.avoids col).symm.trans ?_)
  exact lift_eq S col (fun c t => congrFun (q.project_curve c) t)
    (fun c t => congrFun (q.project_field c) t)

theorem rep_in_net [TopologicalSpace C] {L : SphereLink C} {F : SphereFraming L}
    {h : L.Avoids S} {δ : ℝ} (q : Representative F S h δ v w ε) (col : C → D) :
    classOf F col ∈ models S (net v col) := by
  rw [net_rounded q.toFramedRounding,rep_eq q]
  exact ⟨_,rfl⟩

end LeanK6.Divisibility.Strands
end

