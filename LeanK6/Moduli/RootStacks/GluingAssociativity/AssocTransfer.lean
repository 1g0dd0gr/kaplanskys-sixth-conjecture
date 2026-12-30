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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocSlots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {p : ArrayAt t M} {q : ArrayAt s M} {eval : GluingFactor C D → M}
    {f : Index t → M} {g : Index s → M}
    (h : Grafted J C D G) (compat : Fits J p q eval) (x : Records C p f) (y : Records D q g)

omit [Fact (2 ≤ s)] in
include x h compat in
theorem outer_eq {P : Cut t} {Q : Cut n} (d : Q.val = outerSet J P.val) (b : Q.val ∈ G.vertices) :
    eval (left_correction h P) * f (.inr P) = signal G (weave J p q) (.inr Q) := by
  have v : P.val ∈ C.vertices := Classical.byContradiction fun e => outer_inactive h d e b
  let N := P.strand v
  rw [left_correction,dite_eq_left v,compat.divide,x.node v,
    signal_node _ (V:=h.outNode N) d,nodeValue,nodeValue,
    compat.left (outer_low h N),compat.left (outer_high h N),div_mul_div_comm]

include y h compat in
theorem inner_eq {P : Cut s} {Q : Cut n} (d : Q.val = innerSet J P.val) (b : Q.val ∈ G.vertices) :
    eval (right_correction h P) * g (.inr P) = signal G (weave J p q) (.inr Q) := by
  have v : P.val ∈ D.vertices := Classical.byContradiction fun e => inner_inactive h d e b
  let N := P.strand v
  rw [right_correction,dite_eq_left v,compat.divide,y.node v,
    signal_node _ (V:=h.inNode ht N.val) d,nodeValue,nodeValue,
    compat.right (inner_low h ht N),compat.right (inner_high h ht N),mul_div_mul_left_eq_div,
    div_mul_div_comm]

include x y h compat in
theorem seam_eq {Q : Cut n} (d : Q.val = seam J) :
    eval ((seam_line d).corr h) * (seam_line d).role.eval f g =
      signal G (weave J p q) (.inr Q) := by
  change eval (GluingFactor.right (seam_low h ht hs) / GluingFactor.left (seam_high h ht hs)) *
    (f (.inl (some (pin J))) * g (.inl none)) = _
  rw [compat.divide,x.mark,y.top,signal_node _ (V:=h.inNode ht (D.top hs)) d,nodeValue,
    compat.right (seam_low h ht hs),compat.left (seam_high h ht hs)]
  simp only [pin,div_eq_mul_inv,mul_inv]
  ac_rfl

include x y h compat in
theorem transfer :
    Records G (weave J p q) (fun k => eval ((line J k).corr h) * (line J k).role.eval f g) := by
  rintro (i|Q) b
  · exact mark_eq h compat x y i
  change Q.val ∈ G.vertices at b
  change eval ((line J (.inr Q)).corr h) * (line J (.inr Q)).role.eval f g = _
  rw [line,cut_line]
  split
  next d => exact seam_eq h compat x y d
  split
  next d => exact outer_eq h compat x d.choose_spec b
  split
  next d => exact inner_eq h compat y d.choose_spec b
  next d e a => exact (no_cut h d e a b).elim

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
