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

def slope (d : Data m R) (A B : Distance m) : R :=
  d.read B.a A.b B.b - d.read B.a A.a B.b

variable [Algebra ℂ R] {t : Test T} {q : Coarse T R} {p : Coarse U R}

theorem read_formula (i k j : Fin m)
    (e : ∀ x : Coarse T ℂ, t.Open x → k ∈ support x.curve.coords i j)
    (q : Coarse T R) (h : t.Open q) :
    (coordinates q).read i k j = (Formula.read i k j e).val q h := by
  let g : ∀ (x : Coarse T ℂ) (h : t.Open x), IsUnit ((Formula.second i k j : Formula t).val x h) :=
    fun x u => (x.fraction_finite i k j).mpr (e x u)
  have l := (Formula.second i k j).unit g q h
  apply Reads.read_eq
  change q.num i k j = q.num i k j * (↑l.unit⁻¹ : R) * q.den i k j
  rw [mul_assoc,show _ * q.den i k j = 1 from l.val_inv_mul,mul_one]

theorem slope_formula (A B : Distance m)
    (e : ∀ x : Coarse T ℂ, t.Open x → A.Inside B x.curve)
    (q : Coarse T R) (h : t.Open q) :
    (coordinates q).slope A B = (Formula.ratio A B e).val q h :=
  congrArg₂ (· - ·)
    (read_formula _ _ _ (fun x u => e x u (Formula.endpoints A _).2) q h)
    (read_formula _ _ _ (fun x u => e x u (Formula.endpoints A _).1) q h)

theorem weight_formula (hm : 2 ≤ m) (h : q.Common p) (k : Index m)
    (a : Formula (overlap T U))
    (e : ∀ (x : Coarse T ℂ) (o : x.Meets U), a.val x o = changeAt hm U T x.curve k) :
    (h.weight hm k : R) = a.val q h.meets :=
  (Lines.transition hm (inChart_overlap T U) (inChart_self _) k).equal a
    (fun x o => (Lines.complex _ _ _ _ _ _).trans (e x o).symm) q h.meets

theorem weight_input (hm : 2 ≤ m) (h : q.Common p) (i : Fin m) :
    (h.weight hm (.inl (some i)) : R) =
      (coordinates q).slope (U.marking hm (some i)) (T.marking hm (some i)) := by
  have e (x : Coarse T ℂ) (o : x.Meets U) :=
    (Distance.marking_at hm (overlap_complex.mp o) (some i)).same
      (Distance.marking_at hm x.curve_mem (some i))
  rw [slope_formula _ _ (fun x o => (e x o).le) q h.meets]
  exact weight_formula hm h _ _ (Formula.ratio_complex _ _ _)

theorem weight_output (hm : 2 ≤ m) (h : q.Common p) :
    (h.weight hm (.inl none) : R) =
      (coordinates q).slope (T.marking hm none) (U.marking hm none) := by
  have e (x : Coarse T ℂ) (o : x.Meets U) :=
    (Distance.marking_at hm x.curve_mem none).same
      (Distance.marking_at hm (overlap_complex.mp o) none)
  rw [slope_formula _ _ (fun x o => (e x o).le) q h.meets]
  exact weight_formula hm h _ _ (Formula.ratio_complex _ _ _)

theorem weight_node (hm : 2 ≤ m) (h : q.Common p) (D : Cut m)
    (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices) :
    (h.weight hm (.inr D) : R) =
      (coordinates q).slope (axis (D.strand v)).low (axis (D.strand w)).low *
      (coordinates q).slope (axis (D.strand w)).high (axis (D.strand v)).high := by
  let A := axis (D.strand w)
  let B := axis (D.strand v)
  have l (x : Coarse T ℂ) (o : x.Meets U) : B.low.Inside A.low x.curve :=
    (B.low_agree A rfl x.curve_mem (overlap_complex.mp o)).le
  have d (x : Coarse T ℂ) (o : x.Meets U) : A.high.Inside B.high x.curve :=
    A.high_le B rfl (overlap_complex.mp o) x.curve_mem
  rw [slope_formula _ _ l q h.meets,slope_formula _ _ d q h.meets]
  refine weight_formula hm h _ (Formula.ratio _ _ l * Formula.ratio _ _ d) fun x o => ?_
  simp only [changeAt,Sum.elim_inr,Cut.transition,dite_eq_left w,dite_eq_left v]
  exact congrArg₂ (· * ·) (Formula.ratio_complex _ _ l x o) (Formula.ratio_complex _ _ d x o)

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
