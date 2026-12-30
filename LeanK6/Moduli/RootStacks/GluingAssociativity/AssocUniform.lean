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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocForks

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

def axisCut (V : T.Node) : Cut m :=
  ⟨V.val.val,V.property,one_lt_card.mpr
    ⟨_,(anchors V.val).left,_,(anchors V.val).right,(anchors V.val).ne⟩⟩

def height (f : Index m → M) (V : T.Vertex) : M :=
  if h : V.val = univ then f (.inl none)
  else f (.inr (axisCut ⟨V,h⟩)) * height f (T.parent ⟨V,h⟩)
termination_by m - V.val.card
decreasing_by
  have a : V.val.card < (T.parent ⟨V,h⟩).val.card := card_lt_card (T.parent_above ⟨V,h⟩)
  have b := card_le_univ (T.parent ⟨V,h⟩).val
  rw [Fintype.card_fin] at b
  omega

theorem height_parent (f : Index m → M) (V : T.Node) :
    height f V.val / height f (T.parent V) = f (.inr (axisCut V)) := by
  rw [height,dite_eq_right V.property]
  exact mul_div_cancel_right _ _

def array (edge : Distance m → M) (diagonal : Fin m → M) : ArrayAt m M :=
  fun i j => if h : i ≠ j then edge ⟨_,_,h⟩ else diagonal i

omit [CommGroup M] in
theorem array_diag (edge : Distance m → M) (diagonal : Fin m → M) (i : Fin m) :
    array edge diagonal i i = diagonal i := dite_eq_right (not_not_intro rfl)

omit [CommGroup M] in
theorem array_edge (edge : Distance m → M) (diagonal : Fin m → M) (A : Distance m) :
    atDist (array edge diagonal) A = edge A := dite_eq_left A.ne

variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)

def spread (T : Tree m) (f : Index m → M) : ArrayAt m M :=
  array (fun A => height f (forkVertex T A)) fun i =>
    (f (.inl (some i)))⁻¹ / height f (T.leaf hm i)

theorem spread_uniform (T : Tree m) (f : Index m → M) : Uniform T (spread T f) := by
  intro A B e
  rw [spread,array_edge,array_edge,same_vertex e]

theorem spread_records (T : Tree m) (f : Index m → M) : Records T (spread T f) f := by
  rintro ((_ | i) | P) a
  · rw [signal,marking,spread,array_edge,anchor_vertex]
    change _ = height f (T.top hm)
    rw [height,dite_eq_left (show (T.top hm).val = univ from rfl)]
  · rw [signal,marking,spread,array_diag,array_edge,anchor_vertex]
    change _ = ((f (.inl (some i)))⁻¹ / height f (T.leaf hm i) * height f (T.leaf hm i))⁻¹
    rw [div_mul_cancel,inv_inv]
  change P.val ∈ T.vertices at a
  let V := P.strand a
  rw [signal_node _ (V:=V) rfl,nodeValue,spread,array_edge,array_edge,
    as_vertex (U:=V.val) (axis V).below,as_vertex (U:=T.parent V) (axis V).above,
    height_parent]
  rfl

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

def weaveSlots (J : Join t s n a) {M : Type} [CommMonoid M] (f : Index t → M)
    (g : Index s → M) (k : Index n) := (line J k).role.eval f g

theorem records_join {p : ArrayAt t M} {q : ArrayAt s M} {f : Index t → M} {g : Index s → M}
    (h : Grafted J C D G) (x : Uniform C p) (y : Uniform D q)
    (v : Records C p f) (w : Records D q g) :
    Records G (weave J p q) (weaveSlots J f g) := by
  intro k b
  exact (one_mul _).symm.trans (transfer h (x.fits J y) v w k b)

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
