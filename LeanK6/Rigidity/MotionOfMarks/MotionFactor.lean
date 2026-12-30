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

public import LeanK6.Rigidity.DualGraphs.GraphOrders
public import LeanK6.Rigidity.MotionOfMarks.MotionGeometric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

variable {α : Type*} (w : List α) {r : ℝ} (a : T.Thin r)
 (e : Fin w.length ≃ J) (f : Frames w.length)
 (s : Path (basepoint w) (projectFramed w (a.orbit e 1,f)))

variable {v : J → ℂ → ℂ}
  {A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card}
  {L : Mark.FrameLaurent v} (M : T.StableLimit A L)
  (gl : SphericalChart.StableWitness.Gluing T) (S : T.StableSections)

def Thin.stableWord
    (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) (v : J → ℂ → ℂ) : List (Γ w) :=
  powers (a.twistAt w e f s gl) ((S.atlas A).nodeOrder gl) ++
    zpowers (a.rotateAt w e f s) ((S.atlas A).markOrder v)

theorem Thin.stable_product :
    a.crossing w e f s
      (loop driving,windFrames e f (Multiplicative.ofAdd (M.componentFrames.exp + T.depthVector A))) =
      (a.stableWord w e f s gl S A v).prod := by
  have frames : (S.atlas A).markOrder v = S.order gl A v := (S.atlas A).mark_order gl M
  rw [Thin.stableWord,(S.atlas A).node_order gl M,frames,M.plumbing_order gl,S.order_eq gl M,
    ←a.edge_is_twist,←a.mark_is_rotation]
  exact a.multitwist w e f s gl A _

structure Thin.DisjointProduct (g : Γ w) : Prop where
  sizes : ∀ C : T.Seam, 2 ≤ C.val.card ∧ 2 ≤ C.valᶜ.card
  smoothings : ∀ (C : T.Seam) (t : ℂ), plumbingScalar gl C t = t ^ smoothingOrder gl C
  positive : ∀ C : T.Seam, 0 < smoothingOrder gl C
  circles : Pairwise (fun C D : T.Seam => Disjoint (seamCircle gl C r) (seamCircle gl D r))
  annuli : Pairwise (fun C D : T.Seam => Disjoint (seamBand gl C r) (seamBand gl D r))
  homeomorphisms : Pairwise (fun C D : T.Seam => Disjoint (moved gl C r) (moved gl D r))
  starts : ∀ (C : T.Seam) x, turnSphere gl C r 0 x = x
  isotopies : ∀ C : T.Seam, Continuous (fun u : I × ℂ => turnMap gl C r u.1 u.2)
  rotations : ∀ i : J, ∀ (t : I) (j : Fin w.length),
    (framePath e f (Pi.single i 1) t j).val =
      if e j = i then (f j).val * (positiveCircle t : ℂ) else (f j).val
  normalized : ∀ (C : T.Seam) (t : Rotate.Node.Param) (i : Fin w.length),
    Rotate.Node.componentFrame (Thin.selection e (seamDial gl C)) f (localFrame C.val ∘ e) t.val i =
      (f i).val
  tangent : ∀ (i : J) (t : ℂ), t ∈ ball (0 : ℂ) M.radius → t ≠ 0 →
    let C := S.carrier gl A i
    HasDerivAt (fun u : ℂ => (z i t + u * (v i t / t ^ S.order gl A v i) -
      C.property.center t) / t ^ T.splitDepth C.val) (L.factor i t) 0
  commuting : ∀ x ∈ a.generators w e f s gl, ∀ y ∈ a.generators w e f s gl, Commute x y
  equation : g = (a.stableWord w e f s gl S A v).prod

theorem Thin.disjoint_product (g : Γ w)
    (eq : g = a.crossing w e f s
      (loop driving,windFrames e f (Multiplicative.ofAdd (M.componentFrames.exp + T.depthVector A)))) :
    a.DisjointProduct w e f s M gl S g := by
  refine ⟨fun C => seam_sides gl C A,?_,?_,circles_disjoint gl a,bands_disjoint gl a,
    disjoint_twists gl a,fun C => turn_start gl C,fun C => turn_continuous gl C,
    rotateAt_frame w e f,fun C => component_constant gl C e f,fun i _ => S.renormalized gl M i,
    a.generators_commute w e f s gl,eq.trans (a.stable_product w e f s M gl S)⟩
  · intro C t
    rw [M.plumbing_order gl]
    exact M.plumbing_eq gl C t
  intro C
  rw [M.plumbing_order gl]
  exact contact_positive gl C.property

theorem Thin.word_mem :
    (a.stableWord w e f s gl S A v).prod ∈ Subgroup.closure (a.generators w e f s gl) := by
  let H := Subgroup.closure (a.generators w e f s gl)
  apply H.list_prod_mem
  intro g hg
  rcases List.mem_append.mp hg with u|u
  · obtain ⟨C,_,rfl⟩ := List.mem_map.mp u
    exact H.pow_mem (Subgroup.subset_closure (Or.inl (Set.mem_range_self C))) _
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  exact H.zpow_mem (Subgroup.subset_closure (Or.inr (Set.mem_range_self i))) _

theorem Thin.DisjointProduct.torsion
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (θ : α → Kˣ) (ρ : DiskBraids.colored w →* Module.End K V)
    (N : ℕ) (n : 0 < N) (ph : ∀ i, θ i ^ N = 1) (kill : ∀ b ∈ turns w, (ρ b)^N = 1)
    {g : Γ w} (q : a.DisjointProduct w e f s M gl S g) :
    SNC.TorsionLift (framedAuto w θ ρ) g := by
  refine ⟨_,1,a.generators_finite w e f s gl,one_ne_zero,q.commuting,
    a.generators_torsion w e f s gl θ ρ N n ph kill,?_⟩
  rw [pow_one,q.equation]
  exact a.word_mem w e f s gl S

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
