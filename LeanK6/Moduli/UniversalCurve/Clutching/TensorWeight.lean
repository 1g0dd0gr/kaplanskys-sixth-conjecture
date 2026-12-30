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

public import LeanK6.Moduli.UniversalCurve.Clutching.CommonAxes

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

open Data.Moving
variable [Algebra ℂ R]

theorem input_square {T U : Tree m} {q : Coarse T R} {p : Coarse U R}
    {A B : Distance m} {i : Fin m} (hm : 2 ≤ m) (h : q.Common p)
    (v : At (Data.coordinates q) (some i) A) (w : At (Data.coordinates p) (some i) B) :
    (Data.coordinates q).slope B A * (markedFrame hm p (some i)).compare w 1 =
      (markedFrame hm q (some i)).compare v 1 * (h.weight hm (.inl (some i)) : R) := by
  let e := Data.common_iff.mp h.symm
  have r := frame_square (markedFrame hm q (some i))
    (move_condition e (markedFrame hm p (some i))) v (move_condition e w)
  rw [Data.weight_input,move_frame e]
  rw [At.compare_input (move_condition e w),mul_one,
    At.compare_input (move_condition e (markedFrame hm p (some i))) (markedFrame hm q (some i)),
    mul_one] at r
  exact r

theorem output_square {T U : Tree m} {q : Coarse T R} {p : Coarse U R}
    {A B : Distance m} (hm : 2 ≤ m) (h : q.Common p)
    (v : At (Data.coordinates q) none A) (w : At (Data.coordinates p) none B) :
    (Data.coordinates q).slope A B * (markedFrame hm p none).compare w 1 =
      (markedFrame hm q none).compare v 1 * (h.weight hm (.inl none) : R) := by
  let e := Data.common_iff.mp h.symm
  have r := frame_square (markedFrame hm q none)
    (move_condition e (markedFrame hm p none)) v (move_condition e w)
  rw [Data.weight_output,move_frame e]
  rw [At.compare_output (move_condition e w),mul_one,
    At.compare_output (move_condition e (markedFrame hm p none)) (markedFrame hm q none),
    mul_one] at r
  exact r

open Sew Data.Moving

variable {C' : Tree t} {D' : Tree s} {G' : Tree n}
variable {u : Coarse C R} {v : Coarse D R} {u' : Coarse C' R} {v' : Coarse D' R}
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

theorem tensor_weight (h : Grafted J C D G) (h' : Grafted J C' D' G')
    (b : u.Common u') (c : v.Common v') :
    (weld_common h h' b c).weight hn (Band.node J) *
      ((line J (Band.node J)).corr h').val u' v' =
      ((line J (Band.node J)).corr h).val u v *
        (b.weight ht (Band.left J) * c.weight hs (Band.right s)) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_mul,normal_weight h h' b c,
    correction_tangents,correction_tangents]
  rw [mul_mul_mul_comm,input_square ht b
    ((graftAxis h u v).at_high (from_chart h u v)) ((graftAxis h' u' v').at_high (from_chart h' u' v')),
    output_square hs c ((graftAxis h u v).at_low (from_chart h u v))
      ((graftAxis h' u' v').at_low (from_chart h' u' v')),mul_mul_mul_comm]
  rfl

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
