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

public import LeanK6.Moduli.MarkedSpheres.Fractions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C D : Tree m} {i j k : Fin m} {p : C.Data} {q : Curves m}

theorem plumb_continuous (h : p ∈ C.region) : ContinuousAt C.plumb p := by
  apply (embedding.tendsto_nhds_iff).mpr
  change ContinuousAt (Curves.coords ∘ C.plumb) p
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun j => ?_
  obtain ⟨a,b,ha,hb,e⟩ := C.rational i k j
  apply ((quot_continuousAt (e p h).1).comp_of_eq
    (ha.continuous.continuousAt.prodMk hb.continuous.continuousAt) rfl).congr
  filter_upwards [C.region_open.mem_nhds h] with z hz
  change quot (a z) (b z) = (C.plumb z).coords i k j
  rw [plumb_eq hz]
  exact (e z hz).2.symm

theorem read_continuous (h : q ∈ C.locus) {U : C.Vertex} (hi : i ∈ U.val) :
    ContinuousAt (fun t => readPos t U i) q := by
  have e : Continuous fun t : Curves m => t.coords (first U) i (second U) :=
    (continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_apply _).comp embedding.continuous))
  exact (value_continuousAt (locus_finite h (anchors U) hi)).comp
    (f:=fun t : Curves m => t.coords (first U) i (second U)) e.continuousAt

theorem recover_continuous (h : q ∈ C.locus) : ContinuousAt C.recover q :=
  (continuousAt_pi.mpr (fun s : C.Free => read_continuous h s.2.property.1.1)).prodMk
    (continuousAt_pi.mpr (fun V : C.Node =>
      (read_continuous h ((C.parent_above V).1 (canonical_second V.val).1)).sub
        (read_continuous h ((C.parent_above V).1 (first_mem V.val)))))

def patch (C : Tree m) : OpenPartialHomeomorph (Curves m) C.Data where
  toFun := C.recover
  invFun := C.plumb
  source := C.locus
  target := C.region
  map_source' _ h := recover_mem h
  map_target' _ h := by rw [plumb_eq h]; exact smooth_mem_locus h
  left_inv' _ h := by rw [plumb_eq (recover_mem h),smooth_recover h]
  right_inv' _ h := by rw [plumb_eq h,recover_smooth h]
  open_source := C.locus_open
  open_target := C.region_open
  continuousOn_toFun _ h := (recover_continuous h).continuousWithinAt
  continuousOn_invFun _ h := (plumb_continuous h).continuousWithinAt

theorem read_regular (h : p ∈ C.region)
    (e : (C.plumb p).coords i k j ≠ OnePoint.infty) :
    ContDiffAt ℂ ⊤ (fun t => value ((C.plumb t).coords i k j)) p := by
  obtain ⟨a,b,ha,hb,f⟩ := C.rational i k j
  have w (z) (hz : z ∈ C.region) : (C.plumb z).coords i k j = quot (a z) (b z) := by
    rw [plumb_eq hz]
    exact (f z hz).2
  have ne : b p ≠ 0 := fun he => e (by rw [w p h,quot,ite_eq_left he])
  apply (ha.contDiffAt.div hb.contDiffAt ne).congr_of_eventuallyEq
  filter_upwards [C.region_open.mem_nhds h] with t ht
  dsimp only [Pi.div_apply]
  rw [w t ht,quot]
  split
  · rename_i eq
    rw [eq,div_zero]
    rfl
  rfl

end Tree

theorem Tree.overlap {C D : Tree m} {p : C.Data} (h : p ∈ C.region) (d : C.plumb p ∈ D.locus) :
    ContDiffAt ℂ ⊤ (D.recover ∘ C.plumb) p := by
  have e (U : D.Vertex) (i : Fin m) (hi : i ∈ U.val) :
      ContDiffAt ℂ ⊤ (fun t => readPos (C.plumb t) U i) p :=
    read_regular h (locus_finite d (anchors U) hi)
  exact (contDiffAt_pi.mpr (fun s : D.Free => e _ _ s.2.property.1.1)).prodMk
    (contDiffAt_pi.mpr (fun V : D.Node =>
      (e _ _ ((D.parent_above V).1 (canonical_second V.val).1)).sub
        (e _ _ ((D.parent_above V).1 (first_mem V.val)))))

end LeanK6.Divisibility.Moduli
end
