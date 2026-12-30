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

public import LeanK6.Moduli.UniversalCurve.Representability.MarkedLines
public import LeanK6.Moduli.RootStacks.Ratios.JetMarking
public import LeanK6.Moduli.RootStacks.Fibers.NodeTangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d e : Data m R}

theorem Rel.read (h : d.Rel e) (i k j : Fin m) : d.read i k j = e.read i k j := by
  by_cases a : IsUnit (d.den i k j)
  · exact ((reads a).transfer h).read_eq.symm
  have b : ¬ IsUnit (e.den i k j) := fun l => a ((reads l).transfer h.symm).unit
  rw [Data.read,Data.read,dite_eq_right a,dite_eq_right b]

theorem Rel.slope (h : d.Rel e) (A B : Distance m) : d.slope A B = e.slope A B := by
  rw [Data.slope,Data.slope,h.read,h.read]

variable [Algebra ℂ R]

def coefficient (h : d.Fits T) (k : Index m) : R :=
  k.elim (fun _ => 0) fun D =>
    if v : D.val ∈ T.vertices then
      Universal.parameterOf (Moving.Seam.ofTree h (D.strand v))
    else 1

theorem coefficient_node (h : d.Fits T) (V : T.Node) :
    coefficient h (.inr (Tree.cut V)) = d.read (axis V).i (axis V).j (axis V).k := by
  simp only [coefficient,Sum.elim_inr,Tree.cut,dite_eq_left V.val.property]
  exact Universal.smoothing_coordinate (Moving.Seam.ofTree h V)

theorem coefficient_outside (h : d.Fits T) (D : Cut m) (v : D.val ∉ T.vertices) :
    coefficient h (.inr D) = 1 := by
  simp only [coefficient,Sum.elim_inr,dite_eq_right v]

def seamChange (a : d.Fits T) (b : d.Fits U) (D : Cut m) : R :=
  if v : D.val ∈ T.vertices then
    if w : D.val ∈ U.vertices then
      (Moving.Seam.ofTree b (D.strand w)).normalFactor (Moving.Seam.ofTree a (D.strand v))
    else coefficient a (.inr D)
  else invUnit (coefficient b (.inr D))

def tangent {hm : 2 ≤ m} (x : d.Frames hm T) (y : d.Frames hm U) (i : Option (Fin m)) : R :=
  Universal.atSection y x i 1

def transition {hm : 2 ≤ m} (a : d.Fits T) (b : d.Fits U)
    (x : d.Frames hm T) (y : d.Frames hm U) (k : Index m) : R :=
  k.elim (tangent x y) (seamChange a b)

variable {q : Coarse T R} {p : Coarse U R}

theorem coefficient_eq (h : (coordinates q).Rel d) (k : Index m) :
    coefficient ((fits q).transfer h) k = q.sectionAt k := by
  rcases k with a|D
  · rfl
  by_cases v : D.val ∈ T.vertices
  · let V := D.strand v
    have e : (coordinates q).Reads (axis V).i (axis V).j (axis V).k (q.normal V) :=
      Coarse.Reads.axis_normal q V
    exact (coefficient_node _ V).trans ((e.transfer h).read_eq.trans
      (Coarse.section_node _ V).symm)
  rw [coefficient_outside _ D v,Coarse.section_outside _ _ v]

theorem seam_eq (hm : 2 ≤ m) (h : q.Common p) (g : (coordinates q).Rel d) (D : Cut m) :
    seamChange ((fits q).transfer g) ((fits p).transfer ((common_iff.mp h.symm).trans g)) D = (h.weight hm (.inr D) : R) := by
  have e := h.weight_section hm (.inr D)
  by_cases v : D.val ∈ T.vertices
  · rw [seamChange,dite_eq_left v]
    by_cases w : D.val ∈ U.vertices
    · rw [dite_eq_left w,weight_node hm h D v w,g.slope,g.slope]
      let B := Moving.Seam.ofTree ((fits q).transfer g) (D.strand v)
      let A := Moving.Seam.ofTree ((fits p).transfer ((common_iff.mp h.symm).trans g)) (D.strand w)
      change A.normalFactor B = d.slope B.bottom A.bottom * d.slope A.top B.top
      by_cases z : A.t = 0
      · refine A.normal_at_node B z ?_ ?_
        · exact contains_of (axis (D.strand w)).high (axis (D.strand v)).high
            (fun x u => (axis (D.strand w)).high_le (axis (D.strand v)) rfl
              (overlap_complex.mp u) x.curve_mem) h g
        · exact branch_axis D w v h.symm ((common_iff.mp h.symm).trans g)
      rw [Moving.Seam.normalFactor,dite_eq_right z]
      have low : d.infinityJet A.bottom B.bottom = TrivSqZeroExt.inr (d.slope B.bottom A.bottom) :=
        branch_jet D v w h g
      let P := axis (D.strand w)
      let Q := axis (D.strand v)
      have high : d.finiteJet A.top B.top 0 =
          TrivSqZeroExt.inl (d.read Q.i Q.j Q.k * d.read Q.i P.i Q.j) +
            TrivSqZeroExt.inr (d.slope A.top B.top) :=
        parent_jet D v w h g
      rw [low,high,TrivSqZeroExt.snd_inr,TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl,TrivSqZeroExt.snd_inr,zero_add]
    rw [dite_eq_right w,coefficient_eq g]
    rw [Coarse.section_outside _ D w,mul_one] at e
    exact e.symm
  have l : (coordinates p).Rel d := (common_iff.mp h.symm).trans g
  rw [seamChange,dite_eq_right v,coefficient_eq l]
  rw [Coarse.section_outside _ D v] at e
  have r := IsUnit.of_mul_eq_one_right _ e
  rw [invUnit,dite_eq_left r]
  exact r.mul_left_inj.mp (r.val_inv_mul.trans e.symm)

theorem transition_eq (hm : 2 ≤ m) (h : q.Common p) (g : (coordinates q).Rel d) (k : Index m) :
    transition ((fits q).transfer g) ((fits p).transfer ((common_iff.mp h.symm).trans g))
      (frames hm g) (frames hm ((common_iff.mp h.symm).trans g)) k = (h.weight hm k : R) := by
  rcases k with (_|i)|D
  · simp only [transition,Sum.elim_inl,tangent,Universal.atSection_eq,output_jet,mul_one,weight_output hm h,g.slope]
  · simp only [transition,Sum.elim_inl,tangent,Universal.atSection_eq,input_jet,mul_one,weight_input hm h,g.slope]
  exact seam_eq hm h g D

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
