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

public import LeanK6.LinkInvariants.RibbonTangles.Ports
public import LeanK6.LinkInvariants.RibbonTangles.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Simultaneous port permutations as contractions (§5.2)
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


open LeanK6.IntegralTensors.Permutation LeanK6.GroundField LeanK6.TracePairing
open Numbering Module

variable {I J L : Type*} {K : Type*} [Field K]
    {d : L → ℕ} {C : I → L} {s t : J → List I}
    {N : ℕ} {D : Diag K d}

/-- The graph operation with structural weight separated. -/
def Vertices (N : ℕ) (D : Diag K d) (C : I → L) (s t : J → List I)
    (a : Coefficient (fun i => d (C i)) s t → K) : Prop :=
  ∀ j, (t j).length ≤ 2 ∧
    ∃ F, D ((s j).map C) ((t j).map C) F ∧
      ∀ x y, a ⟨j,x,y⟩ = ((N : K)^2)^(if (t j).length = 2 then 1 else 0 : ℕ) *
        F (promote d C (t j) x) (promote d C (s j) y)

section Placement
variable {r n : ℕ} {j : Fin r → J} {F : Frame n}
    (B : Placement (fun i => d (C i)) s t j F) (i : Fin n)
    {a : Coefficient (fun i => d (C i)) s t → K}

theorem Vertices.local_piece (h : Vertices N D C s t a) (v : Fin r) :
    ∃ A : Chart K d (edge B), Piece (graph B i) D (edge B) {v} [] A ∧
      (graph B i).outputs v ≤ 2 ∧ ∀ x : F.Word,
        a ⟨j v,B.wired i x v⟩ =
          ((N : K)^2)^(if (graph B i).outputs v = 2 then 1 else 0 : ℕ) *
            A (chooseIndices B x) (chooseIndices B x) := by
  obtain ⟨ht,Y,hY,hy⟩ := h (j v)
  obtain ⟨A,hA,ha⟩ := Shows.number hY (in_labels B i v) (out_labels B v)
  have hu : Ends (graph B i).dst {v} [] _ := wires_ends (inputs B i) v
  have hv : Ends (graph B i).src {v} [] _ := wires_ends B.outputs v
  have ho : (graph B i).outputs v = (t (j v)).length := by
    rw [hv.count,wires,List.length_ofFn]
  refine ⟨A,⟨_,_,hu,hv,hA⟩,ho.trans_le ht,fun x => ?_⟩
  rw [ho,ha _ _ _ _ (from_inputs B i v x) (from_outputs B i v x)]
  exact hy _ _

theorem Vertices.network (h : Vertices N D C s t a) :
    ∃ A : Entries (Fin r) (Index d (edge B)) K,
      Network (graph B i) D (edge B) A ∧ (∀ v, (graph B i).outputs v ≤ 2) ∧
      (∑ x : F.Word, ∏ v, a ⟨j v,B.wired i x v⟩) =
        contract (weighted N (graph B i) A) := by
  choose A hA ho he using h.local_piece B i
  refine ⟨A,hA,ho,?_⟩
  rw [contract,← (chooseIndices B).sum_comp]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun v _ => he v x

end Placement

theorem Vertices.diagrams {p : ℕ} [Fact p.Prime]
    {D : Diag (PadicAlgCl p) d} {Allowed : PadicAlgCl p → Prop}
    {a : Coefficient (fun i => d (C i)) s t → PadicAlgCl p}
    (h : Vertices N D C s t a) (κ : Calculus D N Allowed)
    (hN : N ≠ 0) (hJ : ∀ x, Allowed x → AtLeast (finiteValue p) 0 x) :
    Diagrams (fun i => d (C i)) s t p a := by
  classical
  intro r j n F B i
  obtain ⟨A,hA,ho,he⟩ := h.network B i
  unfold Placement.contraction LeanK6.IntegralTensors.Orbit.copies
  rw [he]
  exact complete κ (finiteValue_normalized p) (finiteValue_nonarch p) hN hJ hA ho

section Structural
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t₀ : Table ι}
    {b : Basis ι K H} {hb : Fits b t₀} {C : I → Color b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {D : Diag K (fun X : Color b hb => X.d)}

theorem ofMap_promote (C : I → Color b hb) (l : List I)
    (x : WordIndex (fun i => (C i).d) l) :
    ofMap C l (promote Color.d C l x) = x := by
  induction l with
  | nil =>
    funext k
    exact k.elim0
  | cons a l ih =>
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp only [ofMap,promote,splitHead,Fin.cases_succ]
      exact congrFun (ih (fun j => x j.succ)) k

def Structural (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (N : ℕ)
    (D : Diag K (fun X : Color b hb => X.d)) : Prop :=
  ∀ {s t : List (Color b hb)} {F}, Finite hs N s t F →
    t.length ≤ 2 ∧ ∃ G, D s t G ∧
      ∀ x y, F x y = ((N : K)^2)^(if t.length = 2 then 1 else 0 : ℕ) * G x y

theorem System.vertices {a : Coefficient (fun i => (C i).d) s t → K}
    (h : System hs N C s t a) (hD : Structural hs N D) : Vertices N D C s t a := by
  intro j
  obtain ⟨ht,F,hF,hval⟩ := hD (h j)
  rw [List.length_map] at ht
  refine ⟨ht,F,hF,fun x y => ?_⟩
  simpa only [ofMap_promote,List.length_map] using
    hval (promote Color.d C (t j) x) (promote Color.d C (s j) y)

end Structural
end LeanK6.Ribbon
