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

public import LeanK6.Moduli.UniversalCurve.Clutching.CutAxis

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

open TrivSqZeroExt

namespace Weld
variable (w : Weld J x y z)

abbrev dual := w.push (inlHom R R)

abbrev FirstOrder := {p : Data.Curve (overDual z) // center z p = w.node}

abbrev PairTangent (J : Join t s n a) (x : Data t R) (y : Data s R) :=
  Tangent x (some (peg J)) × Tangent y none

theorem center_left (p : Data.Curve (overDual z)) :
    center x (w.dual.select_left.contract p) = w.select_left.contract (center z p) := by
  obtain ⟨_,rfl⟩ := Quotient.exists_rep p
  rfl

theorem center_right (p : Data.Curve (overDual z)) :
    center y (w.dual.select_right.contract p) = w.select_right.contract (center z p) := by
  obtain ⟨_,rfl⟩ := Quotient.exists_rep p
  rfl

def differential : w.FirstOrder ↪ PairTangent J x y where
  toFun p := (⟨w.dual.select_left.contract p.val,by
      rw [w.center_left,p.property,node,(w.split_right _).1]⟩,
    ⟨w.dual.select_right.contract p.val,by
      rw [w.center_right,p.property,node,(w.split_right _).2]⟩)
  inj' p q h := Subtype.ext (w.dual.recover
    (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h))

end Weld

namespace CutAxis
variable (A : CutAxis J z) (w : Weld J x y z)

def infinitesimal (u v : R) := point (A.chart.deform (A.vanish w) u v).point

theorem left_derivative (u v : R) :
    w.dual.select_left.contract (A.infinitesimal w u v) =
      ((A.at_high w).frame u).val := by
  have p := (A.pull (inlHom R R)).high_coordinate w.dual (A.infinitesimal w u v)
  let z' := A.chart.deform (A.vanish w) u v
  have h : eval A.chart.ik (point z'.point) = PLine.affine (inr u) :=
    (eval_finite _ _ _).mpr z'.high
  apply Eq.symm
  apply (A.at_high w).parametrize_eq (p:=w.dual.select_left.project z'.point)
  change (w.dual.select_left.project z'.point).AffineAt A.high.a A.high.b
    (inl (x.read A.high.a (peg J) A.high.b) + inr u)
  rw [← A.high_origin,(Data.Reads.zero _ _ _).read_eq,inl_zero,zero_add]
  exact (eval_finite _ A.high.ne _).mp (p.symm.trans h)

theorem right_derivative (u v : R) :
    w.dual.select_right.contract (A.infinitesimal w u v) =
      ((A.at_low w).frame v).val := by
  have p := (A.pull (inlHom R R)).low_coordinate w.dual (A.infinitesimal w u v)
  let z' := A.chart.deform (A.vanish w) u v
  have h : eval A.chart.ij (point z'.point) = reciprocal (inr v) :=
    (eval_reciprocal _ _ _).mpr z'.low
  apply Eq.symm
  apply (A.at_low w).parametrize_eq (p:=w.dual.select_right.project z'.point)
  exact (eval_reciprocal _ A.low.ne _).mp (p.symm.trans h)

def directions (u v : R) : w.FirstOrder := by
  refine ⟨A.infinitesimal w u v,w.recover ?_ ?_⟩
  · rw [← w.center_left,A.left_derivative w]
    exact (((A.at_high w).frame u).property).trans (w.split_right _).1.symm
  · rw [← w.center_right,A.right_derivative w]
    exact (((A.at_low w).frame v).property).trans (w.split_right _).2.symm

theorem differential_directions (u v : R) :
    w.differential (A.directions w u v) = ((A.at_high w).frame u,(A.at_low w).frame v) :=
  Prod.ext (Subtype.ext (A.left_derivative w _ _)) (Subtype.ext (A.right_derivative w _ _))

def splitTangent : w.FirstOrder ≃ Weld.PairTangent J x y :=
  Equiv.ofBijective w.differential ⟨w.differential.injective,by
    rintro ⟨p,q⟩
    obtain ⟨u,rfl⟩ := (A.at_high w).frame.surjective p
    obtain ⟨v,rfl⟩ := (A.at_low w).frame.surjective q
    exact ⟨A.directions w u v,A.differential_directions w _ _⟩⟩

theorem directions_change (B : CutAxis J z) (u v : R) :
    A.directions w u v =
      B.directions w ((A.at_high w).compare (B.at_high w) u)
        ((A.at_low w).compare (B.at_low w) v) := by
  apply w.differential.injective
  rw [differential_directions,differential_directions]
  simp only [At.compare,Equiv.trans_apply,Equiv.apply_symm_apply]

end CutAxis

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
