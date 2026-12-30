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

public import LeanK6.LinkInvariants.Braiding.BraidClosure
public import LeanK6.LinkInvariants.Braiding.Word
public import LeanK6.ColoredSpheres.RibbonOperators.Loops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.Statements LeanK6.IntegralTensors.RegularMeridian

namespace Script
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] {n : ℕ} {d : Fin n → ℕ}
    (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J))) {p q : List (Fin n)}

theorem realizes (u : Script p q) (m : ℕ) (hp : p.length = m) :
    ∃ f : Closure.X ρ p ≃ₗ[K] Closure.X ρ q,
      Tracks (letter ρ) T (u.word m hp) f ∧
      Links.value (Closure.atoms ρ) T hs u.draw = Closure.matrix ρ p q f := by
  induction u generalizing m with
  | wires p =>
    exact ⟨_,track_refl (letter ρ) T m p,(Closure.mat_id ρ p).symm⟩
  | positive i j p =>
    exact ⟨_,track_edge (letter ρ) T 0 hp,Closure.up_matrix ρ T hs i j p⟩
  | negative i j p =>
    exact ⟨_,(track_edge (letter ρ) T 0 (p:=i::j::p) hp).inv,Closure.down_matrix ρ T hs i j p⟩
  | push i u ih =>
    subst m
    obtain ⟨f,hf,ef⟩ := ih _ rfl
    refine ⟨_,hf.push i rfl,?_⟩
    rw [draw,Links.value,Links.value,ef,Closure.mat_inside]
  | cat u v ih ik =>
    obtain ⟨f,hf,ef⟩ := ih m hp
    obtain ⟨g,hg,eg⟩ := ik m (u.length_eq.symm.trans hp)
    refine ⟨_,hf.cat hg,?_⟩
    rw [draw,Links.value,ef,eg,Closure.mat_trans]

theorem operator (u : Script p p) :
    Links.value (Closure.atoms ρ) T hs u.draw =
      Closure.matrix ρ p p (artinLoops ρ T p u.braid).val := by
  obtain ⟨f,hf,ef⟩ := u.realizes ρ T hs _ rfl
  have e : f = (artinLoops ρ T p u.braid).val :=
    hf.unique (liftLoop_track (letter ρ) T u.braid)
  rw [ef,e]

end Script
end LeanK6.Divisibility.Braiding
end
