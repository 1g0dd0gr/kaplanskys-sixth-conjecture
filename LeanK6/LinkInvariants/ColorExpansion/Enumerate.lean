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

public import LeanK6.LinkInvariants.ColorExpansion.Compose

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon Colors

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {δ : Fin n → ℕ} {N : D → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K δ} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    (S : ∀ i, Summands ρ (P i))

theorem enumerate (p : Tangle D a b) (i : Index S a) (j : Index S b) :
    Enumerates S p i j (recolor S p i j) := by
  induction p with
  | stack f g u v =>
    rw [recolor]
    exact enumerates_stack S (u i) (fun l => v l j)
  | beside f g u v =>
    rw [recolor]
    exact enumerates_beside S (u i.1 j.1) (v i.2 j.2)
  | cup w o =>
    rw [recolor]
    exact enumerates_cup S w o j.1 j.2
  | cap w o =>
    rw [recolor]
    exact enumerates_cap S w o i.1 i.2
  | wires a =>
    rw [recolor]
    exact enumerates_match S (.wires a) i j i
      (.wires (detailed S a i))
      (.wires (simple S a i))
      (Forward.wires _ a)
      (.wires (original S a i))
      (.wires (atomic S a i))
  | assoc a b c =>
    rw [recolor]
    exact enumerates_match S (.assoc a b c) i j (i.1.1,i.1.2,i.2)
      (.assoc (detailed S a i.1.1) (detailed S b i.1.2) (detailed S c i.2))
      (.assoc (simple S a i.1.1) (simple S b i.1.2) (simple S c i.2))
      (forward_assoc _ a b c)
      (.assoc (original S a i.1.1) (original S b i.1.2) (original S c i.2))
      (.assoc (atomic S a i.1.1) (atomic S b i.1.2) (atomic S c i.2))
  | assocInv a b c =>
    rw [recolor]
    exact enumerates_match S (.assocInv a b c) i j ((i.1,i.2.1),i.2.2)
      (.assocInv (detailed S a i.1) (detailed S b i.2.1) (detailed S c i.2.2))
      (.assocInv (simple S a i.1) (simple S b i.2.1) (simple S c i.2.2))
      (Forward.assocInv _ a b c)
      (.assocInv (original S a i.1) (original S b i.2.1) (original S c i.2.2))
      (.assocInv (atomic S a i.1) (atomic S b i.2.1) (atomic S c i.2.2))
  | left a =>
    rw [recolor]
    exact enumerates_match S (.left a) i j i.2
      (.left (detailed S a i.2))
      (.left (simple S a i.2))
      (forward_left _ a)
      (.left (original S a i.2))
      (.left (atomic S a i.2))
  | leftInv a =>
    rw [recolor]
    exact enumerates_match S (.leftInv a) i j ((),i)
      (.leftInv (detailed S a i))
      (.leftInv (simple S a i))
      (Forward.leftInv _ a)
      (.leftInv (original S a i))
      (.leftInv (atomic S a i))
  | right a =>
    rw [recolor]
    exact enumerates_match S (.right a) i j i.1
      (.right (detailed S a i.1))
      (.right (simple S a i.1))
      (forward_right _ a)
      (.right (original S a i.1))
      (.right (atomic S a i.1))
  | rightInv a =>
    rw [recolor]
    exact enumerates_match S (.rightInv a) i j (i,())
      (.rightInv (detailed S a i))
      (.rightInv (simple S a i))
      (forward_rightInv _ a)
      (.rightInv (original S a i))
      (.rightInv (atomic S a i))
  | over a b =>
    rw [recolor]
    exact enumerates_match S (.over a b) i j (i.2,i.1)
      (.over (detailed S a i.1) (detailed S b i.2))
      (.over (simple S a i.1) (simple S b i.2))
      (Forward.over _ a b)
      (.over (original S a i.1) (original S b i.2))
      (.over (atomic S a i.1) (atomic S b i.2))
  | under a b =>
    rw [recolor]
    exact enumerates_match S (.under a b) i j (i.2,i.1)
      (.under (detailed S a i.1) (detailed S b i.2))
      (.under (simple S a i.1) (simple S b i.2))
      (Forward.under _ a b)
      (.under (original S a i.1) (original S b i.2))
      (.under (atomic S a i.1) (atomic S b i.2))

end LeanK6.Divisibility.ColorExpansion
end

