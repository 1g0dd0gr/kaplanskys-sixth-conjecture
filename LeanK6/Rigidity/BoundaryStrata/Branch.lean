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

public import LeanK6.Rigidity.BoundaryStrata.Shape

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
open Grafted
variable {s t n a : ℕ} {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}

theorem branched {S : Cluster m} {C : Tree m} {i j k l : Fin m}
    (f : C.Fork S i j) (hk : k ∈ S) (hl : l ∈ S) :
    C.coord i k j = C.coord i l j ↔ C.point S k = C.point S l := by
  rw [f.finite hk,f.finite hl,OnePoint.coe_eq_coe,Moduli.normalize,Moduli.normalize,
    div_left_inj₀ (sub_ne_zero.mpr f.split.symm),sub_left_inj]

theorem out_branch (h : Grafted J C D G) (V : C.Vertex)
    {i k : Fin n} (hi : i ∈ (h.outside V).val) :
    k ∈ Tree.branch (h.outside V) i ↔ J.out k ∈ Tree.branch V (J.out i) := by
  obtain ⟨u,v,p,f,g⟩ := h.outer_fork V
  rw [Tree.branch,Tree.branch,Finset.mem_filter,Finset.mem_filter]
  change k ∈ outerSet J V.val ∧ G.point (outerSet J V.val) k = G.point (outerSet J V.val) i ↔ _
  rw [mem_outerSet]
  apply and_congr_right
  intro hk
  rw [← branched g (mem_outerSet.mpr hk) hi,← branched f hk (mem_outerSet.mp hi)]
  have e : G.coord = _ := h
  rw [e,Join.ratio,Join.ratio,ite_eq_right p,ite_eq_right p]

theorem in_branch (h : Grafted J C D G) (V : D.Vertex)
    {i k : Fin n} (hi : i ∈ (h.inside V).val) :
    k ∈ Tree.branch (h.inside V) i ↔
      k ∈ run n a s ∧ J.into k ∈ Tree.branch V (J.into i) := by
  obtain ⟨u,v,hu,hv,f,g⟩ := h.inner_fork V
  rw [Tree.branch,Tree.branch,Finset.mem_filter,Finset.mem_filter]
  change k ∈ innerSet J V.val ∧ G.point (innerSet J V.val) k = G.point (innerSet J V.val) i ↔ _
  rw [mem_innerSet,and_assoc]
  apply and_congr_right
  intro hk
  apply and_congr_right
  intro hx
  rw [← branched g (mem_innerSet.mpr ⟨hk,hx⟩) hi,← branched f hx (mem_innerSet.mp hi).2]
  have e : G.coord = _ := h
  have p := And.intro hu hv
  rw [e,Join.ratio,Join.ratio,ite_eq_left p,ite_eq_left hk,ite_eq_left p,
    ite_eq_left (mem_innerSet.mp hi).1]

theorem out_threshold (J : Join t s n a) (k : Fin n) (b : ℕ) :
    (J.out k).val < b ↔ k.val < outerCut a s b := by
  have := J.one
  rw [Join.out_val,outerCut]
  split_ifs <;> omega

theorem out_start (J : Join t s n a) (k : Fin t) :
    ∃ z : Fin n, z.val = outerCut a s k.val ∧ J.out z = k := by
  have := J.one
  have e := J.sum
  let z : Fin n := ⟨outerCut a s k.val,by unfold outerCut;split <;> omega⟩
  refine ⟨z,rfl,Fin.ext ?_⟩
  rw [Join.out_val]
  change (if outerCut _ _ _ < _ then outerCut _ _ _
    else if outerCut _ _ _ < _ then _ else outerCut _ _ _ - _) = _
  unfold outerCut
  split_ifs <;> omega

end LeanK6.Divisibility.RootForms.Strata
end
