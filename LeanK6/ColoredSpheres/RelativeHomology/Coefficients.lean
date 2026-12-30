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

public import LeanK6.ColoredSpheres.RelativeHomology.Local

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Coefficient maps commute with reading a locally exact form. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X Y V W J K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [AddCommGroup W] {x y z : X} {u v : Y}

namespace Form

variable {Z : Type*} [AddCommGroup Z] (D : Form X V J) (E : Form Y W K)
  (φ : V →+ Z) (ψ : W →+ Z) (p : Path x y) (q : Path u v)

def post : Form X Z J where
  U := D.U
  op := D.op
  cov := D.cov
  g i x := upgrade φ (D.g i x)
  trans := by
    intro i j x hi hj
    filter_upwards [D.trans i j x hi hj] with y hy
    rw [← map_inv,← map_mul,← map_inv,← map_mul,hy]

theorem post_read : φ (read D p) = read (post D φ) p := by
  apply Agree.readings
  intro t i j hi hj
  filter_upwards [p.continuous.continuousAt.eventually (D.trans i j (p t) hi hj)] with s hs
  have eq := D.glue i j (p t) (p s) hs.symm
  have e := congrArg Multiplicative.toAdd eq
  change -(D.g i (p t)).toAdd + (D.g i (p s)).toAdd =
    -(D.g j (p t)).toAdd + (D.g j (p s)).toAdd at e
  change φ ((D.g i (p s)).toAdd - (D.g i (p t)).toAdd) =
    φ (D.g j (p s)).toAdd - φ (D.g j (p t)).toAdd
  rw [← sub_eq_neg_add,← sub_eq_neg_add] at e
  rw [e,map_sub]

def Compare : Prop :=
  ∀ t i j, p t ∈ D.U i → q t ∈ E.U j →
    ∀ᶠ s in 𝓝 t, φ ((D.g i (p s)).toAdd - (D.g i (p t)).toAdd) =
      ψ ((E.g j (q s)).toAdd - (E.g j (q t)).toAdd)

theorem Compare.eq (h : Compare D E φ ψ p q) : φ (read D p) = ψ (read E q) := by
  rw [post_read E ψ q]
  apply Agree.readings
  intro t i j hi hj
  filter_upwards [h t i j hi hj] with s hs
  rw [hs,map_sub]
  rfl

end Form
end LeanK6.PeriodMaps.Atlas

