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

public import LeanK6.Moduli.UniversalCurve.Clutching.JetWeld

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

theorem frame_chain {d : Data m R} {l : Option (Fin m)} {A B E : Distance m}
    (h : At d l A) (g : At d l B) (k : At d l E) :
    g.compare k 1 * h.compare g 1 = h.compare k 1 := by
  have e : g.compare k (h.compare g 1) = h.compare k 1 := by
    simp only [At.compare,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [← e]
  cases l
  · rw [At.compare_output g,At.compare_output g,mul_one]
  · rw [At.compare_input g,At.compare_input g,mul_one]

theorem frame_square {d : Data m R} {l : Option (Fin m)} {A B P Q : Distance m}
    (a : At d l A) (b : At d l B) (p : At d l P) (q : At d l Q) :
    q.compare p 1 * b.compare q 1 = a.compare p 1 * b.compare a 1 := by
  rw [frame_chain,frame_chain]

theorem move_condition {d e : Data m R} {l : Option (Fin m)} {A : Distance m}
    (h : d.Rel e) (g : At d l A) : At e l A := by
  have r {B : Distance m} {i : Fin m} (z : d.reaches B i) : e.reaches B i :=
    Data.reads ((Data.Reads.transfer z h).unit)
  cases l with
  | none =>
    have u : Output d A := g
    exact fun i => r (u i)
  | some i =>
    have u : Input d i A := g
    exact Input.mk (r u.finite) (fun _ x => ⟨r (u.minimal x).1,r (u.minimal x).2⟩)

theorem move_frame {d e : Data m R} {l : Option (Fin m)} {A B : Distance m}
    (s : d.Rel e) (h : At d l A) (g : At d l B) (u : R) :
    h.compare g u = (move_condition s h).compare (move_condition s g) u := by
  cases l
  · rw [At.compare_output,At.compare_output,s.slope]
  · rw [At.compare_input,At.compare_input,s.slope]

open Sew Data.Moving
variable [Algebra ℂ R]
variable {C' : Tree t} {D' : Tree s} {G' : Tree n}
variable {u : Coarse C R} {v : Coarse D R} {u' : Coarse C' R} {v' : Coarse D' R}
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

def axisAt (h : Grafted J C D G) (g : z.Fits G) : CutAxis J z where
  chart := Seam.ofTree g (h.inNode ht (D.top hs))
  side i := by
    change i ∈ innerSet J univ ↔ i ∈ run n a s
    simp only [mem_innerSet,mem_univ,and_true]

theorem normal_weight (h : Grafted J C D G) (h' : Grafted J C' D' G')
    (b : u.Common u') (c : v.Common v') :
    ((weld_common h h' b c).weight hn (Band.node J) : R) =
      (Data.coordinates u).slope (graftAxis h' u' v').high (graftAxis h u v).high *
      (Data.coordinates v).slope (graftAxis h u v).low (graftAxis h' u' v').low := by
  let k := weld_common h h' b c
  let A := graftAxis h u v
  let B := axisAt h' ((Data.fits _).transfer (Data.common_iff.mp k.symm))
  have r : B.chart.normalFactor A.chart =
      (Data.coordinates u).slope B.high A.high *
      (Data.coordinates v).slope A.low B.low :=
    CutAxis.relative_comparison (S:=Universal.spec R) B A (from_chart h u v)
  have e := Data.seam_eq hn k (Data.Rel.refl _) (Band.seamCut J)
  rw [Data.seamChange,dite_eq_left (Band.seam_vertices J h),
    dite_eq_left (Band.seam_vertices J h')] at e
  exact e.symm.trans r

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
