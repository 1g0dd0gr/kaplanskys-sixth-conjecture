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

public import LeanK6.LinkInvariants.Colorings.Pairings

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400

namespace LeanK6.Divisibility.Colors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open Matrix
open scoped Kronecker

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {C : Type} {N : C → ℕ}

section Shift
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

theorem reverse_shift {e : X ≃ Y} {u : Z ≃ W} {A : Matrix X Z K} {B : Matrix Y W K}
    (h : Rep.shift K e * A = B * Rep.shift K u) :
    Rep.shift K e.symm * B = A * Rep.shift K u.symm := by
  have inv : Rep.shift K u * Rep.shift K u.symm = 1 := Rep.shift_shift u.symm
  rw [← Matrix.mul_one B, ← inv, ← Matrix.mul_assoc B, ← h, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Rep.shift_shift, Matrix.one_mul]

end Shift

variable {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K}
    (S : ∀ c, Summands ρ (P c))
variable (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem match_sum {a b : Ends C} (t : Tangle C a b) (i : Index S a) (j : Index S b)
    {k : Index S b} (g : Tangle (Fin n) (simple S a i) (simple S b k))
    (e : Links.value P T hs t * inc S a i = inc S b k * Links.value (Code.simple ρ) T hs g) :
    (matchEnd S k g j).sum ρ T hs = proj S b j * (Links.value P T hs t * inc S a i) := by
  rw [e,← Matrix.mul_assoc]
  unfold matchEnd
  split
  · next h =>
    subst j
    rw [diagonal, Matrix.one_mul, Colorings.sum_one]
  · next h =>
    rw [off_diagonal S _ _ _ (Ne.symm h), Matrix.zero_mul, Colorings.sum_none]

theorem stack_sum {a b u : Ends C} (f : Tangle C a b) (g : Tangle C b u)
    (i : Index S a) (j : Index S u) :
    ∑ k, (proj S u j * (Links.value P T hs g * inc S b k)) *
          (proj S b k * (Links.value P T hs f * inc S a i)) =
      proj S u j * (Links.value P T hs (.stack f g) * inc S a i) := by
  let A := proj S u j * Links.value P T hs g
  let B := Links.value P T hs f * inc S a i
  calc
    _ = ∑ k, A * (inc S b k * proj S b k) * B := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A,B,Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.sum_mul,← Matrix.mul_sum,total,Matrix.mul_one]
      simp only [A,B,Links.value,Matrix.mul_assoc]

theorem by_color {a b : Ends C} (t : Tangle C a b) (i : Index S a) (j : Index S b) :
    (recolor S t i j).sum ρ T hs = proj S b j * (Links.value P T hs t * inc S a i) := by
  induction t with
  | wires a =>
    rw [recolor]
    apply match_sum
    rw [Links.value,Links.value,Matrix.one_mul,Matrix.mul_one]
  | stack f g hf hg =>
    rw [recolor, Colorings.sum_stack]
    simp_rw [hf,hg]
    exact stack_sum S T hs f g i j
  | beside f g hf hg =>
    rw [recolor, Colorings.sum_beside, hf, hg, Links.value, inc,proj,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  | assoc a b c =>
    rw [recolor]
    apply match_sum
    exact (Rep.assoc_natural (inc S a i.1.1) (inc S b i.1.2) (inc S c i.2)).symm
  | assocInv a b c =>
    rw [recolor]
    apply match_sum
    exact reverse_shift (Rep.assoc_natural (inc S a i.1) (inc S b i.2.1) (inc S c i.2.2)).symm
  | left a =>
    rw [recolor]
    apply match_sum
    exact Links.left_shift (inc S a i.2)
  | leftInv a =>
    rw [recolor]
    apply match_sum
    exact reverse_shift (Links.left_shift (inc S a i))
  | right a =>
    rw [recolor]
    apply match_sum
    exact Links.right_shift (inc S a i.1)
  | rightInv a =>
    rw [recolor]
    apply match_sum
    exact reverse_shift (Links.right_shift (inc S a i))
  | over a b =>
    rw [recolor]
    apply match_sum
    exact Rep.natural T _ _ _ _ (intertwines S a i.1) (intertwines S b i.2)
  | under a b =>
    rw [recolor]
    apply match_sum
    exact Rep.natural (T.reverse hs) _ _ _ _ (intertwines S a i.1) (intertwines S b i.2)
  | cup c o =>
    rw [recolor,inc,Matrix.mul_one]
    exact cup_sum S T hs c o j.1 j.2
  | cap c o =>
    rw [recolor,proj,Matrix.one_mul]
    exact cap_sum S T hs c o i.1 i.2

variable [CharZero K] [∀ i, NeZero (d i)]

theorem closed_sum (t : Tangle C .empty .empty) :
    let f := recolor S t () ()
    FramedLink.value P T hs ρ (Quot.mk Isotopic t) =
      ∑ i, FramedLink.value (Code.simple ρ) T hs ρ (Quot.mk Isotopic (f.diagram i)) := by
  have h := by_color S T hs t () ()
  rw [proj,inc,Matrix.mul_one,Matrix.one_mul] at h
  unfold Colorings.sum at h
  have e := congrArg (fun A => A () ()) h.symm
  rw [Matrix.sum_apply] at e
  exact e

theorem additivity (ρ : J ≃ₐ[K] SplitAlg K d)
    (P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K) (L : FramedLink C) :
    ∃ (I : Code.Carrier) (F : I.base → FramedLink (Fin n)),
      L.value P T hs ρ = ∑ i, (F i).value (Code.simple ρ) T hs ρ := by
  obtain ⟨t⟩ := L
  let D := fun c => Classical.choice (summands ρ (P c))
  let f := recolor D t () ()
  exact ⟨f.labelings,fun i => Quot.mk Isotopic (f.diagram i), closed_sum D T hs t⟩

end LeanK6.Divisibility.Colors
end
