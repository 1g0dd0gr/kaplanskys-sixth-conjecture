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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocRoom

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


namespace Same

def roomHop (e : P.Same Q) (x : ∀ i, Room (d i) r) :
    Room.From (P.rooms x) (Q.rooms x) :=
  ⟨1,by rw [one_smul,rooms_label,rooms_label,e.labelled]⟩

theorem angle_mul (e : P.Same Q) (x : ∀ i, Room (d i) r) (k : Index n)
    (b : Live (P.tree fun i => (x i).base.tree) k) :
    rescale Fact.out (Q.rooms x).base.tree (P.rooms x).base.tree (P.rooms x).label.proj k *
      (Q.angles (fun i => Sew.belongs_base (x i)) k : ℂ) =
      (P.angles (fun i => Sew.belongs_base (x i)) k : ℂ) := by
  rw [rooms_tree,rooms_tree,rooms_proj,← e.angle_div (fun i => Sew.belongs_base (x i)) k b]
  exact congrArg Units.val (div_mul_cancel _ _)

theorem hop_scale (e : P.Same Q) (x : ∀ i, Room (d i) r) (k : Index n)
    (b : Live (P.tree fun i => (x i).base.tree) k) :
    (Room.transfer (e.roomHop x)).scale k = 1 := by
  have d := congrArg (fun z => z.scale k) (Sew.adjust_square (e.roomHop x))
  change (rescale Fact.out (Q.rooms x).base.tree (P.rooms x).base.tree (P.rooms x).label.proj k *
    (weightAt Fact.out (Q.rooms x).base.tree (turns n r 1) k).val.val) *
      (Sew.adjust (Q.rooms x)).scale k =
      (Sew.adjust (P.rooms x)).scale k * (Room.transfer (e.roomHop x)).scale k at d
  rw [map_one,weight_one,show (1 : Phase r).val.val = (1 : ℂ) from rfl,mul_one] at d
  apply mul_left_cancel₀ ((Sew.adjust (P.rooms x)).ne k)
  rw [← d,mul_one,rooms_scale,rooms_scale,← mul_assoc,e.angle_mul x k b,
    e.scalar _ _ k b]

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
