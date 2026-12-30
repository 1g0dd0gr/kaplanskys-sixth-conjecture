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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocTransfer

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

variable {A B : Distance m}

def forkVertex (T : Tree m) (A : Distance m) : T.Vertex := ⟨_,(T.fork A.ne).vertex⟩

theorem vertex_of (T : Tree m) (A : Distance m) : A.locus T.classOf = (forkVertex T A).val :=
  (T.fork A.ne).domain

theorem anchor_vertex (U : T.Vertex) : forkVertex T (anchorPair U) = U :=
  Subtype.ext (anchors U).join_eq

theorem as_vertex {U : T.Vertex} (e : T.Fork U.val A.a A.b) :
    forkVertex T A = U := Subtype.ext e.join_eq

theorem same_vertex (e : A.Same B T.classOf) : forkVertex T A = forkVertex T B :=
  Subtype.ext ((vertex_of T A).symm.trans (Eq.trans e (vertex_of T B)))

theorem same_anchor (T : Tree m) (A : Distance m) : A.Same (anchorPair (forkVertex T A)) T.classOf :=
  Distance.same_of_forks T.locus_self (T.fork A.ne) (anchors (forkVertex T A))

theorem same_everywhere (e : A.Same B T.classOf) {x : Curves m} (d : x ∈ T.locus) :
    A.Same B x := by
  have w : T.Fork (forkVertex T B).val A.a A.b := (same_vertex e) ▸
    (show T.Fork (forkVertex T A).val A.a A.b from T.fork A.ne)
  exact Distance.same_of_forks d w (T.fork B.ne)

def Uniform (T : Tree m) (p : ArrayAt m M) :=
  ∀ {A B : Distance m}, A.Same B T.classOf → atDist p A = atDist p B

variable (h : Grafted J C D G) {U V : Distance n}
include h in
theorem split_pair (e : U.Same V G.classOf) :
    (∃ (a : (outer J).Visible U) (b : (outer J).Visible V),
      (Focus.project a).Same (Focus.project b) C.classOf) ∨
    (∃ (a : (inner J).Visible U) (b : (inner J).Visible V),
      (Focus.project a).Same (Focus.project b) D.classOf) := by
  have d : G.join U.a U.b = G.join V.a V.b := congrArg Subtype.val (same_vertex e)
  by_cases u : U.a ∈ run n a s ∧ U.b ∈ run n a s
  · have p := J.into_ne U.ne u.1 u.2
    rw [h.inner_join U.ne u.1 u.2] at d
    by_cases v : V.a ∈ run n a s ∧ V.b ∈ run n a s
    · rw [h.inner_join V.ne v.1 v.2] at d
      right
      refine ⟨⟨u.1,u.2,p⟩,⟨v.1,v.2,J.into_ne V.ne v.1 v.2⟩,?_⟩
      rw [Distance.Same,vertex_of,vertex_of]
      exact Band.inner_injective J d
    rw [h.outer_join V.ne v] at d
    exact (h.no_overlap ⟨_,(C.fork (J.out_ne V.ne v)).vertex⟩ ⟨_,(D.fork p).vertex⟩ d.symm.subset).elim
  have p := J.out_ne U.ne u
  rw [h.outer_join U.ne u] at d
  by_cases v : V.a ∈ run n a s ∧ V.b ∈ run n a s
  · rw [h.inner_join V.ne v.1 v.2] at d
    exact (h.no_overlap ⟨_,(C.fork p).vertex⟩
      ⟨_,(D.fork (J.into_ne V.ne v.1 v.2)).vertex⟩ d.subset).elim
  rw [h.outer_join V.ne v] at d
  left
  refine ⟨⟨trivial,trivial,p⟩,⟨trivial,trivial,J.out_ne V.ne v⟩,?_⟩
  rw [Distance.Same,vertex_of,vertex_of]
  exact Band.outer_injective J d

variable {p : ArrayAt t M} {q : ArrayAt s M}

theorem at_outer (p : ArrayAt t M) (q : ArrayAt s M) (e : (outer J).Visible U) :
    atDist (weave J p q) U = atDist p (Focus.project e) :=
  outside J p q fun w => e.ne (J.out_same w.1 w.2)

theorem at_inner (p : ArrayAt t M) (q : ArrayAt s M) (e : (inner J).Visible U) :
    atDist (weave J p q) U = (p (pin J) (pin J))⁻¹ * atDist q (Focus.project e) := by
  rw [atDist,inside J _ _ e.left e.right,ite_eq_right U.ne]
  rfl

include h in
theorem Uniform.combine (x : Uniform C p) (y : Uniform D q) : Uniform G (weave J p q) := by
  intro A B e
  rcases split_pair h e with ⟨a,b,d⟩|⟨a,b,d⟩
  · rw [at_outer p q a,at_outer p q b,x d]
  rw [at_inner p q a,at_inner p q b,y d]

theorem Uniform.fits (J : Join t s n a) (x : Uniform C p) (y : Uniform D q) :
    Fits J p q (fun _ : GluingFactor C D => (1 : M)) where
  inverse _ := inv_one.symm
  divide _ _ := (div_self' _).symm
  left u := by rw [at_outer p q u.visible,x (u.same C.locus_self),one_mul]
  right u := by rw [at_inner p q u.visible,y (u.same D.locus_self),one_mul]

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
