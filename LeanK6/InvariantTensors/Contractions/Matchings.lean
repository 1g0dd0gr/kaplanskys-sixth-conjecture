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

public import LeanK6.InvariantTensors.Contractions.Balance
public import LeanK6.InvariantTensors.Contractions.Assemble

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.TensorContractions

open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit LeanK6.GroundField
open LeanK6.TracePairing LeanK6.IntegralTensors.Permutation

variable {I O : Type*} {p : ℕ} [Fact p.Prime]
    {r n : ℕ} {j : Fin r → O} {F : Frame n}
    {d : I → ℕ} {s t : O → List I}

/-- Pair every output of every copy with a unique input of the same
color. Loops, repeated labels and parallel pairs are allowed. -/
structure Matching (s t : O → List I) (j : Fin r → O) where
  pair : Port t j ≃ Port s j
  preserves : ∀ z, label s j (pair z) = label t j z

namespace Matching

/-- Copy each output index to exactly its matched input. -/
def transfer (M : Matching s t j) (w : Values d t j) : Values d s j := fun z =>
  finCongr (congrArg d (by rw [← M.preserves, M.pair.apply_symm_apply])) (w (M.pair.symm z))

/-- Sum a product over all output indices. -/
def value (M : Matching s t j) (a : Coefficient d s t → PadicAlgCl p) :=
  ∑ w : Values d t j, Orbit.copies d s t a j ((splitPorts d s t j).symm (w,M.transfer w))

theorem value_eq_contraction (M : Matching s t j) (a : Coefficient d s t → PadicAlgCl p)
    (B : Placement d s t j F) (i : Fin n)
    (h : ∀ z, M.pair (B.outputs z) = B.inputs ⟨z.1,F.perm i z.1 z.2⟩) :
    M.value a = B.contraction a i := by
  classical
  symm
  unfold value Placement.contraction
  rw [← B.unpackOut.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  apply congrArg (Orbit.copies d s t a j)
  apply (splitPorts d s t j).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  funext z
  obtain ⟨u,rfl⟩ := (B.outputs.trans M.pair).surjective z
  apply Fin.ext
  change ((splitPorts d s t j (B.wired i w)).2 (M.pair (B.outputs u))).val =
    (B.unpackOut w (M.pair.symm (M.pair (B.outputs u)))).val
  rw [M.pair.symm_apply_apply,h u]
  exact (B.matching i w u).symm

/-- A placement determines a bijection independently of the straightening condition on its
permutations. -/
def ofPlacement (B : Placement d s t j F) (i : Fin n) : Matching s t j where
  pair := B.outputs.symm.trans ((Equiv.sigmaCongrRight (F.perm i)).trans B.inputs)
  preserves z := by
    obtain ⟨u,rfl⟩ := B.outputs.surjective z
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sigmaCongrRight_apply,
      B.in_label,B.out_label]

theorem ofPlacement_value (a : Coefficient d s t → PadicAlgCl p)
    (B : Placement d s t j F) (i : Fin n) :
    (ofPlacement B i).value a = B.contraction a i := by
  apply value_eq_contraction
  intro z
  simp only [ofPlacement,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sigmaCongrRight_apply]

/-- If an index assignment exists, the singleton identity frame suffices.
The prescribed pairing is incorporated into the *input* numbering. -/
theorem realize [Finite I] (M : Matching s t j) (w : Values d t j) :
    ∃ (F : Frame 1) (B : Placement d s t j F),
      ∀ z, M.pair (B.outputs z) = B.inputs ⟨z.1,F.perm 0 z.1 z.2⟩ := by
  classical
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let a := fun i => portCount t j (e i)
  let E := numbering t j e a (fun _ => rfl)
  have hE := numbering_label t j e a (fun _ => rfl)
  have valid (i : Fin (Fintype.card I)) : Retained (d (e i)) (Equiv.refl (Fin (a i))) := by
    intro k m h
    cases h with
    | one k =>
      have h := (w (E ⟨i,k⟩)).isLt
      rw [← hE ⟨i,k⟩]
      exact lt_of_le_of_lt (Nat.zero_le _) h
    | step _ h h' => exact (not_lt_of_ge h.le h').elim
  let F : Frame 1 := ⟨Fintype.card I,a,d ∘ e,fun _ _ => Equiv.refl _,
    fun _ => valid,fun i j h => (h.ne (Subsingleton.elim i j)).elim⟩
  let B : Placement d s t j F := ⟨e,fun _ => rfl,E,E.trans M.pair,hE,
    fun z => (M.preserves _).trans (hE z)⟩
  exact ⟨F,B,fun _ => rfl⟩

end Matching

/-- The full complete-contraction statement for arbitrary color-preserving
bijections, without any retained-permutation restriction. -/
theorem diagrams_iff_matchings [Finite I] (a : Coefficient d s t → PadicAlgCl p) :
    Diagrams d s t p a ↔ ∀ (r : ℕ) (j : Fin r → O) (M : Matching s t j),
      AtLeast (finiteValue p) 0 (M.value a) := by
  constructor
  · intro h r j M
    cases isEmpty_or_nonempty (Values d t j) with
    | inl he => exact Or.inl (by simp [Matching.value])
    | inr he =>
      obtain ⟨w⟩ := he
      obtain ⟨F,B,hB⟩ := M.realize w
      rw [M.value_eq_contraction a B 0 hB]
      exact h r j 1 F B 0
  · intro h r j n F B i
    rw [← Matching.ofPlacement_value a B i]
    exact h r j _

end LeanK6.Divisibility.TensorContractions
