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

public import LeanK6.Moduli.UniversalCurve.Clutching.ClosedProduct
public import LeanK6.Moduli.UniversalCurve.Representability.MarkingChange
public import LeanK6.Moduli.RootStacks.Ratios.JetMarking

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

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Universal

variable {t s n a : ℕ} {J : Join t s n a}
variable {x : Data t S.unop} {y : Data s S.unop} {z : Data n S.unop}

namespace CutAxis
variable (A B : CutAxis J z)
variable (w : Weld J x y z)

open TrivSqZeroExt

theorem meeting_left :
    Universal.node (S:=S) A.chart (A.vanish w) =
      (w.leftMap (S:=S)).map (Universal.point (global (S:=S) x) (some (peg J))) := by
  rw [← embed_marked,Relative.map_embed]
  exact congrArg (embed (S:=S) z) (A.node_origin w).symm

theorem meeting_right :
    Universal.node (S:=S) A.chart (A.vanish w) =
      (w.rightMap (S:=S)).map (Universal.point (global (S:=S) y) none) := by
  rw [A.meeting_left w]
  exact ((w.relative_meet _ _).mpr ⟨rfl,rfl⟩)

theorem first_velocity (u v : S.unop) :
    (w.dual.firstMap (S:=dual S)).map (jet (S:=S) A.chart (A.vanish w) u v) =
      (tangentFrame (S:=S) (A.at_high w) u).val := by
  rw [jet,Relative.map_embed]
  exact congrArg (embed (S:=dual S) _) (A.left_derivative w u v)

theorem second_velocity (u v : S.unop) :
    (w.dual.secondMap (S:=dual S)).map (jet (S:=S) A.chart (A.vanish w) u v) =
      (tangentFrame (S:=S) (A.at_low w) v).val := by
  rw [jet,Relative.map_embed]
  exact congrArg (embed (S:=dual S) _) (A.right_derivative w u v)

theorem jet_change (u v : S.unop) :
    jet (S:=S) A.chart (A.vanish w) u v =
      jet (S:=S) B.chart (B.vanish w)
        ((A.at_high w).compare (B.at_high w) u) ((A.at_low w).compare (B.at_low w) v) := by
  apply (w.dual.closedEquiv (S:=dual S)).injective
  apply Subtype.ext
  apply Prod.ext
  · change (w.dual.firstMap (S:=dual S)).map _ = (w.dual.firstMap (S:=dual S)).map _
    rw [A.first_velocity w,B.first_velocity w,← transition (S:=S),Equiv.apply_symm_apply]
  · change (w.dual.secondMap (S:=dual S)).map _ = (w.dual.secondMap (S:=dual S)).map _
    rw [A.second_velocity w,B.second_velocity w,← transition (S:=S),Equiv.apply_symm_apply]

theorem relative_normal :
    A.chart.normalFactor B.chart =
      (A.at_high w).compare (B.at_high w) 1 * (A.at_low w).compare (B.at_low w) 1 := by
  let p := A.chart.deform (A.vanish w) 1 1
  let u := (A.at_high w).compare (B.at_high w) 1
  let v := (A.at_low w).compare (B.at_low w) 1
  have eq := jet_at (S:=S) B.chart (B.vanish w) u v
  change NodeAt (jet (S:=S) B.chart (B.vanish w)
      ((A.at_high w).compare (B.at_high w) 1) ((A.at_low w).compare (B.at_low w) 1))
      _ _ _ at eq
  rw [← A.jet_change B w] at eq
  have hx : p.point.AffineAt B.chart.top.a B.chart.top.b (inr u) :=
    (finite_embed (S:=dual S) B.chart.top p.point _).mp eq.1
  have hy : p.point.ReciprocalAt B.chart.bottom.a B.chart.bottom.b (inr v) :=
    (north_embed (S:=dual S) B.chart.bottom p.point _).mp eq.2
  rw [Data.Moving.Seam.normalFactor,dite_eq_left (A.vanish w)]
  change (p.point.inverseValue B.chart.bottom).snd * (p.point.finiteValue B.chart.top).snd = _
  rw [Data.Moving.AffineAt.value hx,Data.Moving.ReciprocalAt.value hy,
    snd_inr,snd_inr,mul_comm]

include w in
theorem relative_comparison :
    A.chart.normalFactor B.chart = x.slope A.high B.high * y.slope B.low A.low := by
  rw [A.relative_normal B w,← Universal.transition (S:=S),← Universal.transition (S:=S),
    Universal.input_transition,Universal.output_transition,mul_one,mul_one]

end CutAxis
end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
