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

public import LeanK6.Rigidity.MotionOfMarks.MotionNodes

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

section
open Rotate.Node

def graphFamily (b u : ℂ → ℂ) : Set (ℂ × Line × Line) :=
  {p | p.2 ∈ Rotate.Node.fiber (b p.1) (u p.1)}

private theorem local_reciprocal (b u x y : ℂ) :
    ((↑x,reciprocal y) : Line × Line) ∈ Rotate.Node.fiber b u ↔ (x-b)*y = u := by
  have d := mem_node_chart b u (x-b) y
  rwa [add_sub_cancel] at d

theorem graphFamily_closed {b u : ℂ → ℂ} (cb : Continuous b) (cu : Continuous u) :
    IsClosed (graphFamily b u) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  rintro ⟨t,x,y⟩ ht
  change (x,y) ∉ Rotate.Node.fiber (b t) (u t) at ht
  induction y using OnePoint.rec with
  | coe y =>
    let U : Set (ℂ × Line × ℂ) :=
      {p | p.2.1 ≠ ↑(b p.1 + u p.1 * p.2.2)}
    have hU : IsOpen U := isOpen_ne_fun (continuous_fst.comp continuous_snd)
      (OnePoint.continuous_coe.comp ((cb.comp continuous_fst).add
        ((cu.comp continuous_fst).mul (continuous_snd.comp continuous_snd))))
    let j : ℂ × Line × ℂ → ℂ × Line × Line := Prod.map id (Prod.map id OnePoint.some)
    have hj : IsOpenMap j :=
      (Homeomorph.refl ℂ).isOpenMap.prodMap
        ((Homeomorph.refl Line).isOpenMap.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap)
    refine ⟨j '' U,?_,hj _ hU,⟨(t,x,y),ht,rfl⟩⟩
    rintro _ ⟨⟨a,c,d⟩,e,rfl⟩
    exact e
  | infty =>
    induction x using OnePoint.rec with
    | infty => exact (ht (Or.inl rfl)).elim
    | coe x =>
      let V : Set (ℂ × ℂ × ℂ) := {p | (p.2.1 - b p.1) * p.2.2 ≠ u p.1}
      have hV : IsOpen V := isOpen_ne_fun
        (((continuous_fst.comp continuous_snd).sub (cb.comp continuous_fst)).mul
          (continuous_snd.comp continuous_snd)) (cu.comp continuous_fst)
      let j : ℂ × ℂ × ℂ → ℂ × Line × Line := Prod.map id (Prod.map OnePoint.some reciprocal)
      have hj : IsOpenMap j :=
        (Homeomorph.refl ℂ).isOpenMap.prodMap
          (OnePoint.isOpenEmbedding_coe.isOpenMap.prodMap
            (inversion.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpenMap)
      refine ⟨j '' V,?_,hj _ hV,⟨(t,x,0),?_,?_⟩⟩
      · rintro _ ⟨⟨a,c,d⟩,e,rfl⟩
        exact fun h => e ((local_reciprocal (b a) (u a) c d).mp h)
      · intro h
        have g := (local_reciprocal (b t) (u t) x 0).mpr h
        rw [reciprocal_zero] at g
        exact ht g
      · exact Prod.ext rfl (Prod.ext rfl reciprocal_zero)
end

variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

theorem closed_totalGraph : IsClosed T.totalGraph := by
  let R (P C : T.Component) (e : T.Parent P.val C.val) :=
    {p : ℂ × (T.Component → OnePoint ℂ) | (p.2 P,p.2 C) ∈ T.edgeFiber e p.1}
  have d : T.totalGraph = ⋂ P, ⋂ C, ⋂ e, R P C e := by
    ext p
    simp [totalGraph,graph,R]
  rw [d]
  refine isClosed_iInter fun P => isClosed_iInter fun C => isClosed_iInter fun e => ?_
  have b : Continuous e.offset :=
    continuous_iff_continuousAt.mpr fun t => (e.offset_analyticAt t).continuousAt
  have u : Continuous (fun t : ℂ => t ^ (T.splitDepth C.val - T.splitDepth P.val)) :=
    continuous_id.pow _
  let k : ℂ × (T.Component → OnePoint ℂ) → ℂ × OnePoint ℂ × OnePoint ℂ :=
    fun x => (x.1,x.2 P,x.2 C)
  have hk : Continuous k := continuous_fst.prodMk
    (((continuous_apply P).comp continuous_snd).prodMk ((continuous_apply C).comp continuous_snd))
  exact (graphFamily_closed b u).preimage hk

theorem family_proper : IsProperMap (fun x : T.totalGraph => x.val.1) :=
  isProperMap_fst_of_compactSpace.comp T.closed_totalGraph.isClosedEmbedding_subtypeVal.isProperMap

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
