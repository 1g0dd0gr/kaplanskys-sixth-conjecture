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

public import LeanK6.Moduli.RootStacks.Equations.SewBands

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


theorem node_role : (line J (node J)).role = .joint (left J) (right s) := by
  rw [node,line,cut_line,dite_eq_left (show (seamCut J).val = seam J from rfl)]
  rfl

theorem left_cut (P : Cut t) : (line J (.inr (leftCut J P))).role = .left (.inr P) := by
  have b : (leftCut J P).val ≠ seam J := outer_distinct J P _
  have d : ∃ S : Cut t, (leftCut J P).val = outerSet J S.val := ⟨P,rfl⟩
  rw [line,cut_line,dite_eq_right b,dite_eq_left d]
  have e : d.choose = P := Subtype.ext (outer_injective J d.choose_spec.symm)
  change Role.left (.inr d.choose) = _
  rw [e]

theorem right_cut (P : Cut s) : (line J (.inr (rightCut J P))).role = .right (.inr P) := by
  have b : (rightCut J P).val ≠ seam J := fun h => P.property.1 (inner_injective J h)
  have g : ¬ ∃ S : Cut t, (rightCut J P).val = outerSet J S.val :=
    fun ⟨S,e⟩ => outer_distinct J S _ e.symm
  have d : ∃ S : Cut s, (rightCut J P).val = innerSet J S.val := ⟨P,rfl⟩
  rw [line,cut_line,dite_eq_right b,dite_eq_right g,dite_eq_left d]
  have e : d.choose = P := Subtype.ext (inner_injective J d.choose_spec.symm)
  change Role.right (.inr d.choose) = _
  rw [e]

theorem left_role (i : Index t) (d : i ≠ left J) :
    (line J (leftSlot J i)).role = .left i := by
  rcases i with (_|i)|P
  · rfl
  · have u : i ≠ ⟨a,J.mark⟩ := fun h => d (congrArg (fun i => Sum.inl (some i)) h)
    have v : outMap J i ∉ run n a s := by rwa [← out_eq,out_choice]
    rw [leftSlot,ite_eq_right u,line,mark_line,dite_eq_right v]
    change Role.left (.inl (some (J.out (outMap J i)))) = _
    rw [out_choice]
  exact left_cut J P

theorem right_role (j : Index s) (d : j ≠ right s) :
    (line J (rightSlot J j)).role = .right j := by
  rcases j with (_|j)|P
  · exact (d rfl).elim
  · rw [rightSlot,line,mark_line,dite_eq_left (inMap_mem J j)]
    change Role.right (.inl (some (J.into (inMap J j)))) = _
    rw [in_choice]
  exact right_cut J P

theorem relevant (k : Index n) :
    k = node J ∨ (∃ i, i ≠ left J ∧ k = leftSlot J i) ∨
      (∃ j, j ≠ right s ∧ k = rightSlot J j) ∨ (line J k).role = .empty := by
  rcases k with (_|k)|P
  · exact .inr (.inl ⟨.inl none,by simp [left],rfl⟩)
  · by_cases b : k ∈ run n a s
    · right; right; left
      exact ⟨.inl (some (J.into k)),by simp [right],by rw [rightSlot,inMap_eq _ b]⟩
    have d : J.out k ≠ ⟨a,J.mark⟩ := mt (out_eq J k).mp b
    right; left
    exact ⟨.inl (some (J.out k)),by simp [left,d],by rw [leftSlot,ite_eq_right d,outMap_eq _ b]⟩
  by_cases b : P.val = seam J
  · exact .inl (congrArg Sum.inr (Subtype.ext b))
  by_cases g : ∃ S : Cut t, P.val = outerSet J S.val
  · exact .inr (.inl ⟨.inr g.choose,by simp [left],congrArg Sum.inr (Subtype.ext g.choose_spec)⟩)
  by_cases d : ∃ S : Cut s, P.val = innerSet J S.val
  · exact .inr (.inr (.inl ⟨.inr d.choose,by simp [right],congrArg Sum.inr (Subtype.ext d.choose_spec)⟩))
  right; right; right
  rw [line,cut_line,dite_eq_right b,dite_eq_right g,dite_eq_right d]
  rfl

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
