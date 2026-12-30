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

public import LeanK6.Moduli.UniversalCurve.Clutching.TensorWeight
public import LeanK6.Moduli.UniversalCurve.Clutching.Recovery

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

open Sew Data.Moving
variable [Algebra ℂ R]
variable {C' : Tree t} {D' : Tree s} {G' : Tree n}
variable {u : Coarse C R} {v : Coarse D R} {u' : Coarse C' R} {v' : Coarse D' R}
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

theorem product_formula (J : Join t s n a) (X : Frame C r R) (Y : Frame D r R) :
    let h := grafted J C D
    let A := graftAxis h X.base Y.base
    let w := from_chart h X.base Y.base
    ((Sew.glue J X Y).coeff (Band.node J) : R) =
      ((markedFrame ht X.base (some (peg J))).compare (A.at_high w) 1 *
        (X.coeff (Band.left J) : R)) *
      ((markedFrame hs Y.base none).compare (A.at_low w) 1 *
        (Y.coeff (Band.right s) : R)) := by
  intro h A w
  rw [gluing_coefficient]
  change (markedFrame ht X.base (some (peg J))).compare (A.at_high w) (X.coeff (Band.left J)) *
    (markedFrame hs Y.base none).compare (A.at_low w) (Y.coeff (Band.right s)) = _
  rw [At.compare_input,At.compare_output,At.compare_input,At.compare_output,mul_one,mul_one]

theorem tensor_power (J : Join t s n a) {X : Frame C r R} {Y : Frame D r R}
    {X' : Frame C' r R} {Y' : Frame D' r R}
    (f : Frame.Transport (Sew.glue J X Y) (Sew.glue J X' Y'))
    (b : X.base.Common X'.base) (c : Y.base.Common Y'.base) (l k : Rˣ)
    (e : X.coeff (Band.left J) * l = b.weight ht (Band.left J) * X'.coeff (Band.left J))
    (g : Y.coeff (Band.right s) * k = c.weight hs (Band.right s) * Y'.coeff (Band.right s)) :
    f.scale (Band.node J) ^ r = l * k := by
  let h := grafted J C D
  let h' := grafted J C' D'
  let A := graftAxis h X.base Y.base
  let A' := graftAxis h' X'.base Y'.base
  let w := from_chart h X.base Y.base
  let w' := from_chart h' X'.base Y'.base
  have h₁ := input_square ht b (A.at_high w) (A'.at_high w')
  have h₂ := output_square hs c (A.at_low w) (A'.at_low w')
  apply mul_left_cancel (a:=(Sew.glue J X Y).coeff (Band.node J))
  rw [f.linear]
  change (weld_common h h' b c).weight hn (Band.node J) * _ = _
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_mul,normal_weight h h' b c,product_formula,product_formula]
  have ex := congrArg Units.val e
  have ey := congrArg Units.val g
  rw [Units.val_mul,Units.val_mul] at ex ey
  rw [show (Sum.inl (some (peg J)) : Index t) = Band.left J from rfl] at h₁
  rw [show (Sum.inl none : Index s) = Band.right s from rfl] at h₂
  rw [mul_mul_mul_comm]
  rw [← mul_assoc _ _ (X'.coeff _ : R),← mul_assoc _ _ (Y'.coeff _ : R),h₁,h₂]
  rw [mul_assoc _ _ (X'.coeff _ : R),mul_assoc _ _ (Y'.coeff _ : R),← ex,← ey]
  ring

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
