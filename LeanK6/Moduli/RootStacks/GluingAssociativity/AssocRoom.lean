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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocFactor
public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocTwistLabel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open Moduli.RootCurve
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
local notation "O" => complexPoint
variable [hn : Fact (2 ≤ n)]


def rooms (x : ∀ i, Room (d i) r) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] → Room n r
  | _, .leaf i, _ => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _ => Sew.room J (p.rooms x) (q.rooms x)

theorem rooms_label (P : Plan d n) (x : ∀ i, Room (d i) r) :
    (P.rooms x).label = P.labelled (fun i => (x i).label) := by
  revert hn
  induction P with
  | leaf i => intro; rfl
  | fork J p q hp hq => intro; exact congrArg₂ J.glue hp hq

theorem rooms_proj (P : Plan d n) (x : ∀ i, Room (d i) r) :
    (P.rooms x).label.proj = P.stable (fun i => (x i).label.proj) := by
  rw [rooms_label,proj_eq]

theorem rooms_tree (P : Plan d n) (x : ∀ i, Room (d i) r) :
    (P.rooms x).base.tree = P.tree (fun i => (x i).base.tree) := by
  revert hn
  induction P with
  | leaf i => intro; rfl
  | fork J p q hp hq => intro; exact congrArg₂ (whole J) hp hq

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a)

theorem room_product (x : Room t r) (y : Room s r) (k : Index n) :
    (Sew.adjust (Sew.room J x y)).scale k =
      ((line J k).corr (grafted J x.base.tree y.base.tree)).lift x.label.proj y.label.proj *
      (line J k).role.eval (Sew.adjust x).scale (Sew.adjust y).scale := by
  rw [Sew.adjust_scale,Sew.room_scale]
  have w : (Sew.room J x y).key = (Sew.room J x y).base.tree := rfl
  rw [w,rescale_self,one_mul]
  change _ * (line J k).role.eval (Sew.aligned x).scale (Sew.aligned y).scale = _
  rw [funext (Sew.aligned_scale x),funext (Sew.aligned_scale y)]

omit [Fact (2 ≤ t)] [Fact (2 ≤ s)] in
theorem rooms_scale (P : Plan d n) (x : ∀ i, Room (d i) r) (k : Index n) :
    (Sew.adjust (P.rooms x)).scale k =
      (P.angles (fun i => Sew.belongs_base (x i)) k : ℂ) *
        P.slots (fun i => (Sew.adjust (x i)).scale) k := by
  revert hn
  induction P with
  | leaf i =>
    intro
    rw [angles,Units.val_one,one_mul]
    rfl
  | fork J p q hp hq =>
    intro
    rw [rooms,room_product]
    conv_lhs => lhs; rw [rooms_tree,rooms_tree,rooms_proj,rooms_proj]
    rw [funext fun k => hp k,funext fun k => hq k]
    simp only [angles,slots,weaveSlots,Units.val_mul,Role.val,mul_assoc,Role.mul]
    rfl

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
