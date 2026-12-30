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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocArray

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

def atDist (p : ArrayAt m M) (A : Distance m) := p A.a A.b

def Live (T : Tree m) : Index m → Prop
  | .inl _ => True
  | .inr P => P.val ∈ T.vertices

def nodeValue (p : ArrayAt m M) (V : T.Node) : M :=
  atDist p (axis V).low / atDist p (axis V).high

variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)

def signal (T : Tree m) (p : ArrayAt m M) : Index m → M
  | .inl none => atDist p (T.marking hm none)
  | .inl (some i) => (p i i * atDist p (T.marking hm (some i)))⁻¹
  | .inr P => if h : P.val ∈ T.vertices then nodeValue p (P.strand h) else 1

def Records (T : Tree m) (p : ArrayAt m M) (f : Index m → M) : Prop :=
  ∀ k, Live T k → f k = signal T p k

theorem Records.top {p : ArrayAt m M} {f : Index m → M} (e : Records T p f) :
    f (.inl none) = atDist p (T.marking hm none) := e _ trivial

theorem Records.mark {p : ArrayAt m M} {f : Index m → M} (e : Records T p f) (i : Fin m) :
    f (.inl (some i)) = (p i i * atDist p (T.marking hm (some i)))⁻¹ := e _ trivial

theorem signal_node (p : ArrayAt m M) {P : Cut m} {V : T.Node} (h : P.val = V.val.val) :
    signal T p (.inr P) = nodeValue p V := by
  have k : P.val ∈ T.vertices := h.symm ▸ V.val.property
  have w : P.strand k = V := Subtype.ext (Subtype.ext h)
  rw [signal,dite_eq_left k,w]

theorem Records.node {p : ArrayAt m M} {f : Index m → M} (e : Records T p f)
    {P : Cut m} (h : P.val ∈ T.vertices) :
    f (.inr P) = nodeValue p (P.strand h) :=
  (e (.inr P) h).trans (signal_node p rfl)

structure Fits (J : Join t s n a) (p : ArrayAt t M) (q : ArrayAt s M) (eval : GluingFactor C D → M) : Prop where
  inverse : ∀ u, eval u⁻¹ = (eval u)⁻¹
  divide : ∀ u v, eval (u / v) = eval u / eval v
  left : ∀ {A : Distance n} {B : Distance t} (u : Pivot (outer J) C A B),
    atDist (weave J p q) A = eval (.left u) * atDist p B
  right : ∀ {A : Distance n} {B : Distance s} (u : Pivot (inner J) D A B),
    atDist (weave J p q) A = (p (pin J) (pin J))⁻¹ * (eval (.right u) * atDist q B)

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {p : ArrayAt t M} {q : ArrayAt s M} {eval : GluingFactor C D → M}
    {f : Index t → M} {g : Index s → M}
    (h : Grafted J C D G) (compat : Fits J p q eval) (x : Records C p f) (y : Records D q g)

include x y h compat in
theorem mark_eq (i : Option (Fin n)) :
    eval ((line J (.inl i)).corr h) * (line J (.inl i)).role.eval f g =
      signal G (weave J p q) (.inl i) := by
  cases i with
  | none =>
    change eval (.left (top_pivot h ht hn)) * f (.inl none) = _
    rw [x.top]
    exact (compat.left _).symm
  | some i =>
    rw [line,mark_line]
    by_cases hi : i ∈ run n a s
    · rw [dite_eq_left hi]
      change eval (GluingFactor.right (inner_mark h hs hn i hi))⁻¹ * g (.inl (some (J.into i))) = _
      rw [compat.inverse,y.mark,signal,inside _ _ _ hi hi,ite_eq_left rfl,
        compat.right (inner_mark h hs hn i hi)]
      rw [mul_mul_mul_comm (p (pin J) (pin J)),mul_inv_cancel,one_mul]
      rw [← mul_inv]
      exact congrArg Inv.inv (mul_left_comm _ _ _)
    · rw [dite_eq_right hi]
      change eval (GluingFactor.left (outer_mark h ht hn i hi))⁻¹ * f (.inl (some (J.out i))) = _
      rw [compat.inverse,x.mark,signal,outside _ _ _ (fun b => hi b.1),
        compat.left (outer_mark h ht hn i hi)]
      rw [← mul_inv]
      exact congrArg Inv.inv (mul_left_comm _ _ _)

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
