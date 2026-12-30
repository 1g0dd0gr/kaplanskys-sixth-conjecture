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

public import LeanK6.Moduli.RootStacks.Ratios.Recovery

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
variable {d : Data m R} {V : T.Vertex}
namespace Fits

theorem delta (h : d.Fits T) (f : T.Fork V.val i j) (hk : k ∈ V.val) :
    d.pos V k - d.pos V i = (d.pos V j - d.pos V i) * d.read i k j := by
  rw [h.affine f hk,add_sub_cancel_left]

theorem unit (h : d.Fits T) (f : T.Fork V.val i j) :
    IsUnit (d.pos V j - d.pos V i) := by
  have e := h.delta f (first_mem V)
  have g := h.delta f (canonical_second V).1
  rw [pos_first] at e
  rw [pos_second] at g
  apply IsUnit.of_mul_eq_one_right (d.read i (second V) j - d.read i (first V) j)
  rw [mul_comm,mul_sub,← g,← e]; ring

def chart (h : d.Fits T) : Coarse T R where
  shape := d.shape T
  normal := d.normal T
  admissible := by
    refine (unit_discriminant _ _).mpr fun V i j f => ?_
    rw [h.spread_eq V f.left,h.spread_eq V f.right]
    exact h.unit f.symm

theorem point (h : d.Fits T) (hk : k ∈ V.val) : h.chart.point V k = d.pos V k :=
  h.spread_eq V hk

theorem fork (h : d.Fits T) (f : T.Fork V.val i j) (hk : k ∈ V.val) :
    (h.chart.point V k - h.chart.point V i) * d.den i k j =
      d.num i k j * (h.chart.point V j - h.chart.point V i) := by
  rw [h.point hk,h.point f.left,h.point f.right,h.delta f hk,h.finite f hk]
  ring

theorem away (h : d.Fits T) (f : T.Fork V.val i k) (hj : j ∈ V.val) (g : i ≠ j) :
    (h.chart.point V k - h.chart.point V i) * d.den i k j =
      d.num i k j * (h.chart.point V j - h.chart.point V i) := by
  have v := h.finite f hj
  have e : d.num i k j * d.read i j k = d.den i k j := by
    apply v.unit.mul_left_inj.mp
    rw [mul_assoc,← v,d.reciprocal g f.ne]
  rw [h.point f.right,h.point f.left,h.point hj,h.delta f hj,← e]
  ring

variable [Algebra ℂ R] [Algebra ℂ S]

theorem represents (h : d.Fits T) : (coordinates h.chart).Rel d := by
  intro i k j
  change (h.chart.fraction i k j).1 * d.den i k j = d.num i k j * (h.chart.fraction i k j).2
  unfold Coarse.fraction
  split
  next e =>
    subst j
    rw [d.diag,zero_mul,zero_mul]
  next g =>
    rcases (T.common g k).choose_spec with ⟨f,hk⟩|⟨f,hj⟩
    · exact h.fork f hk
    · exact h.away f hj g

theorem unique (h : d.Fits T) {q : Coarse T R} (e : (coordinates q).Rel d) :
    q = h.chart := eq_of_rel (e.trans h.represents.symm)

theorem push_chart (h : d.Fits T) (f : R →+* S) :
    h.chart.push f = (h.push f).chart := by
  apply (h.push f).unique
  rw [← coordinates_push]
  exact h.represents.push f

end Fits

variable [Algebra ℂ R]

theorem existsUnique_iff (d : Data m R) (T : Tree m) :
    (∃! q : Coarse T R, (coordinates q).Rel d) ↔ d.Fits T := by
  refine ⟨?_,fun h => ⟨h.chart,h.represents,fun _ => h.unique⟩⟩
  rintro ⟨q,h,_⟩
  exact (fits q).transfer h

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
