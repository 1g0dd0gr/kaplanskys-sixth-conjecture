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

public import LeanK6.Moduli.UniversalCurve.Clutching.Derivative
public import LeanK6.Moduli.RootStacks.Equations.SewGlue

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

open Sew
variable [Algebra ℂ R]

theorem pivot_power {T : Tree m} {p : Focus n m} {A : Distance n} {B : Distance m}
    (P : Pivot p T A B) (u : Coarse T R) :
    (P.unit u : R) = (Data.coordinates u).slope (Focus.project P.visible) B :=
  (Data.slope_formula _ _ (t:=1) (fun q _ => (P.same q.curve_mem).le) u isUnit_one).symm

theorem markedFrame {T : Tree m} (ht : 2 ≤ m) (u : Coarse T R) (l : Option (Fin m)) :
    At (Data.coordinates u) l (T.marking ht l) :=
  Data.frames ht (Data.Rel.refl (Data.coordinates u)) l

def tangentPower {T : Tree m} (ht : 2 ≤ m) (u : Frame T r R) (l : Option (Fin m)) :
    Tangent (Data.coordinates u.base) l :=
  (markedFrame ht u.base l).frame (u.coeff (.inl l))

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)

theorem high_change (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) (b : R) :
    (markedFrame ht u (some (peg J))).compare
      ((graftAxis h u v).at_high (from_chart h u v)) b =
        (↑((seam_high h ht hs).unit u)⁻¹ : R) * b := by
  let H := (graftAxis h u v).at_high (from_chart h u v)
  let P := markedFrame ht u (some (peg J))
  let g := (seam_high h ht hs).unit u
  have e : (g : R) = (Data.coordinates u).slope (graftAxis h u v).high
      (C.marking ht (some (peg J))) := pivot_power _ _
  rw [At.compare_input]
  apply congrArg (fun x : R => x * b)
  apply g.isUnit.mul_right_inj.mp
  rw [Units.mul_inv,e]
  exact Data.slope_inverse (H.covers P) (P.covers H)

theorem low_change (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) (b : R) :
    (markedFrame hs v none).compare
      ((graftAxis h u v).at_low (from_chart h u v)) b =
        (↑((seam_low h ht hs).unit v) : R) * b := by
  rw [At.compare_output,pivot_power]
  rfl

variable [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)

theorem correction (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    ((line J (Band.node J)).corr h).val u v =
      (seam_low h ht hs).unit v / (seam_high h ht hs).unit u := by
  rw [Band.node,line,cut_line,dite_eq_left (show (Band.seamCut J).val = Grafted.seam J from rfl)]
  rfl

theorem correction_tangents (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    let A := graftAxis h u v
    let w := from_chart h u v
    (((line J (Band.node J)).corr h).val u v : R) =
      (markedFrame ht u (some (peg J))).compare (A.at_high w) 1 *
        (markedFrame hs v none).compare (A.at_low w) 1 := by
  intro A w
  rw [high_change,low_change,correction,div_eq_mul_inv,Units.val_mul,mul_one,mul_one,mul_comm]

def smoothingPower (A : CutAxis J z) (w : Weld J x y z)
    (b : Tangent x (some (peg J))) (c : Tangent y none) : R :=
  (A.at_high w).frame.symm b * (A.at_low w).frame.symm c

theorem gluing_coefficient (J : Join t s n a) (u : Frame C r R) (v : Frame D r R) :
    let h := grafted J C D
    ((Sew.glue J u v).coeff (Band.node J) : R) =
      smoothingPower (graftAxis h u.base v.base) (from_chart h u.base v.base)
        (tangentPower ht u (some (peg J))) (tangentPower hs v none) := by
  intro h
  change (((line J (Band.node J)).corr h).val u.base v.base *
      (line J (Band.node J)).role.eval u.coeff v.coeff : Rˣ).val =
    (markedFrame ht u.base (some (peg J))).compare
        ((graftAxis h u.base v.base).at_high (from_chart h u.base v.base))
        (u.coeff (Band.left J)) *
      (markedFrame hs v.base none).compare
        ((graftAxis h u.base v.base).at_low (from_chart h u.base v.base))
        (v.coeff (Band.right s))
  rw [high_change,low_change,correction,Band.node_role,Role.eval,div_eq_mul_inv]
  simp only [Units.val_mul]
  ring

theorem gluing_zero (J : Join t s n a) (u : Frame C r R) (v : Frame D r R) :
    (Sew.glue J u v).sectionVal (Band.node J) = 0 := by
  change (line J (Band.node J)).role.eval u.sectionVal v.sectionVal = 0
  rw [Band.node_role,Role.eval,Band.left,u.mark,zero_mul]

theorem gluing_scale (J : Join t s n a) {C' : Tree t} {D' : Tree s}
    {u : Frame C r R} {v : Frame D r R} {u' : Frame C' r R} {v' : Frame D' r R}
    (f : Frame.Transport u u') (g : Frame.Transport v v') :
    (Sew.map J f g).scale (Band.node J) = f.scale (Band.left J) * g.scale (Band.right s) := by
  change (line J (Band.node J)).role.eval f.scale g.scale = _
  rw [Band.node_role]
  rfl

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
