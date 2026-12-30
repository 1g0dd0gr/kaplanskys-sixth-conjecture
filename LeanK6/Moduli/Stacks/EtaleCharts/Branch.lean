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

public import LeanK6.Moduli.Stacks.EtaleCharts.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace EtaleInverse

variable {X Y : Affine} {f : Regular X Y} {x : X.C} {m : ℕ}
  (c : LocalChart X m x) (d : LocalChart Y m (f.map x))

def transition : OpenPartialHomeomorph X.C Y.C :=
  (c.e.symm.trans d.e).restrOpen (f.map ⁻¹' d.e.target)
    (d.e.open_target.preimage f.continuous)

theorem in_source : x ∈ (transition c d).source := by
  refine ⟨⟨c.target,?_⟩,d.target⟩
  change c.e.symm x ∈ d.e.source
  rw [c.coord_eq x c.target, c.coord_centre]
  exact d.source

theorem in_target {y : Y.C} (h : y ∈ (transition c d).target) :
    y ∈ d.e.target ∧ d.coord y.val ∈ c.e.source := by
  have e : y ∈ (c.e.symm.trans d.e).target := h.1
  have k : y ∈ d.e.target := e.1
  exact ⟨k, by rw [← d.coord_eq y k]; exact e.2⟩

theorem agree (p : c.coord = d.coord ∘ f.ambient) :
    EqOn f.map (transition c d) (transition c d).source := by
  intro u hu
  change f.map u = d.e (c.e.symm u)
  rw [c.coord_eq u hu.1.1,p]
  exact (d.recover hu.2).symm

def adjust (p : c.coord = d.coord ∘ f.ambient) : OpenPartialHomeomorph X.C Y.C :=
  let e := transition c d
  let h := agree c d p
  {e with
    toFun := f.map
    map_source' := fun _ hu => by rw [h hu]; exact e.map_source hu
    left_inv' := fun _ hu => by rw [h hu]; exact e.left_inv hu
    right_inv' := fun _ hu => (h (e.map_target hu)).trans (e.right_inv hu)
    continuousOn_toFun := f.continuous.continuousOn}

def ofCharts (p : c.coord = d.coord ∘ f.ambient) : EtaleInverse f x where
  e := adjust c d p
  source := in_source c d
  value := rfl
  g z := (c.e (d.coord z)).val
  smooth y hy :=
    (c.analytic (in_target c d hy).2).comp y.val (d.coord_smooth y (in_target c d hy).1)
  eq y hy := by
    change (c.e (d.e.symm y)).val = _
    rw [d.coord_eq y (in_target c d hy).1]

end EtaleInverse

namespace Etale

variable {X Y : Affine} {f : Regular X Y} {n m : ℕ}

def branch (h : Etale f) (hx : Smooth X n) (hy : Smooth Y m) (x : X.C) :
    EtaleInverse f x :=
  EtaleInverse.ofCharts (h.pull hx (hy.frame (f.map x))).chart
    (hy.chart (f.map x)) rfl

theorem isLocalHomeomorph (h : Etale f) (hx : Smooth X n) (hy : Smooth Y m) :
    IsLocalHomeomorph f.map := fun x =>
  let w := h.branch hx hy x
  ⟨w.e,w.source,w.value.symm⟩

end Etale

end LeanK6.Divisibility.Algebraic
end
