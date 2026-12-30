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

public import LeanK6.Moduli.RootStacks.Rotations.TurnSignal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable {C D : Tree 3} {p q : ArrayAt 3 M}
local notation "h₃" => (by decide : 2 ≤ 3)


theorem distance_locus (T : Tree m) (A : Distance m) :
    (revDist A).locus T.classOf = reverse (A.locus (flipTree T).classOf) := by
  rw [flip_class,post_locus,reverse_reverse]

theorem rev_mark (i : Option (Fin 3)) :
    (revDist ((flipTree C).marking h₃ i)).Same (C.marking h₃ (i.map Fin.rev)) C.classOf := by
  refine Distance.At.same (k:=i.map Fin.rev) ?_ (Distance.marking_at _ C.locus_self _)
  have h := Distance.marking_at h₃ (flipTree C).locus_self i
  cases i with
  | none =>
    change (revDist _).locus C.classOf = univ
    rw [distance_locus,reverse_top_iff]
    exact h
  | some i =>
    refine ⟨?_,fun B b => ?_⟩
    · rw [distance_locus]
      exact (rev_mem _ _).mpr h.1
    have d : i ∈ (revDist B).locus (flipTree C).classOf := by
      rw [flip_class,locus_eq,mem_rev]
      exact b
    rw [Distance.Inside,distance_locus,← reverse_order,reverse_reverse]
    have a := h.2 (revDist B) d
    rw [Distance.Inside,flip_class,locus_eq] at a
    rwa [flip_class]

def marking (C : Tree 3) (p : ArrayAt 3 M) (i : Option (Fin 3)) :=
  atDist p (C.marking h₃ i)

theorem mark_motion (u : Uniform C p) (i : Option (Fin 3)) :
    marking (flipTree C) (motion p) i = marking C p (i.map Fin.rev) / common p := by
  rw [marking,motion_edge,u (rev_mark i)]
  rfl

omit [CommGroup M] in
theorem ordered_marks (u : Uniform C p) (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k)
    (l : ∀ s, s = i ∨ s = j ∨ s = k) (o : C.join i j ⊆ C.join i k) :
    p i j = marking C p (some i) ∧ p i k = marking C p none := by
  let A : Distance 3 := ⟨i,j,a⟩
  let B : Distance 3 := ⟨i,k,b⟩
  have x := C.fork a
  have y := C.fork b
  have z : A.At C.classOf (some i) := by
    refine ⟨?_,fun D d => ?_⟩
    · rw [vertex_of];exact x.left
    have hs : ∃ f ∈ D.locus C.classOf, f ≠ i := by
      by_cases h : D.a = i
      · exact ⟨D.b,by rw [vertex_of];exact (C.fork D.ne).right, h ▸ D.ne.symm⟩
      · exact ⟨D.a,by rw [vertex_of];exact (C.fork D.ne).left,h⟩
    obtain ⟨f,hf,ne⟩ := hs
    have v : D.locus C.classOf ∈ C.vertices := by rw [vertex_of]; exact (C.fork D.ne).vertex
    rw [Distance.Inside,vertex_of]
    rcases l f with h|rfl|rfl
    · exact (ne h).elim
    · exact x.le v d hf
    · exact o.trans (y.le v d hf)
  have t : B.At C.classOf none := by
    change B.locus C.classOf = _
    rw [vertex_of]
    apply eq_univ_of_forall
    intro f
    rcases l f with rfl|rfl|rfl
    · exact y.left
    · exact o x.right
    · exact y.right
  exact ⟨u (z.same (Distance.marking_at h₃ C.locus_self _)),
    u (t.same (Distance.marking_at h₃ C.locus_self _))⟩

theorem mark_product (u : Uniform C p) (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k)
    (l : ∀ s, s = i ∨ s = j ∨ s = k) :
    marking C p (some i) * marking C p none = p i j * p i k := by
  rcases C.nested (C.fork a).vertex (C.fork b).vertex (C.fork a).left (C.fork b).left with h|h
  · obtain ⟨e,f⟩ := ordered_marks u i j k a b l h
    rw [e,f]
  obtain ⟨e,f⟩ := ordered_marks u i k j b a (fun z => (l z).imp_right Or.symm) h
  rw [e,f,mul_comm]


omit [CommGroup M] in
theorem uniform_symm (u : Uniform C p) (i j : Fin 3) : p i j = p j i := by
  by_cases b : i = j
  · subst j;rfl
  apply u (A:=⟨i,j,b⟩) (B:=⟨j,i,Ne.symm b⟩)
  rw [Distance.Same,vertex_of,vertex_of]
  exact C.join_symm _ _

theorem m0 (u : Uniform C p) :
    marking C p (some 0) = p 0 1 * p 0 2 / marking C p none :=
  (eq_div_iff_mul_eq').mpr (mark_product u 0 1 2 (by decide) (by decide) (by decide))

theorem m1 (u : Uniform C p) :
    marking C p (some 1) = p 0 1 * p 1 2 / marking C p none := by
  apply (eq_div_iff_mul_eq').mpr
  rw [mark_product u 1 0 2 (by decide) (by decide) (by decide),uniform_symm u 1 0]

theorem m2 (u : Uniform C p) :
    marking C p (some 2) = p 0 2 * p 1 2 / marking C p none := by
  apply (eq_div_iff_mul_eq').mpr
  rw [mark_product u 2 0 1 (by decide) (by decide) (by decide),
    uniform_symm u 2 0,uniform_symm u 2 1]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
