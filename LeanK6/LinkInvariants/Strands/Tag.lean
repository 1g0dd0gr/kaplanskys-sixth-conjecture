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

public import LeanK6.LinkInvariants.Strands.Fields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

open StereoChange Spatial Regularization

def names (X : Class D) : Prop :=
  Quot.lift (fun a : Colored D => Bijective a.color) (by
    intro i j h
    cases h with
    | move => rfl
    | @relabel C B _ _ L M F G a b u =>
      change Bijective a = Bijective b
      have e : b ∘ u.components = a := funext u.colors
      rw [← e]
      apply propext
      exact u.components.bijective.of_comp_iff _) X

def rename (r : D → B) (X : Class D) : Class B :=
  Quot.lift (fun a : Colored D => classOf a.frame (r ∘ a.color)) (by
    intro i j h
    cases h with
    | move a u => exact motion_class u _
    | @relabel C B _ _ L M F G a b u =>
      exact relabel_class (a:=r ∘ a) (b:=r ∘ b) (F:=F) (G:=G)
        ⟨u.components,fun c => congrArg r (u.colors c),u.angle,u.degree,u.smooth,u.positive,
          u.traces,u.vectors⟩) X

variable [Finite C] [Finite B] {X Y : Class D}

theorem kind_rigid {L : C1Link C E3} {col : C → D}
    (x : X ∈ kind S L col) (y : Y ∈ kind S L col)
    (u : names X) (e : canonical X = canonical Y) : X = Y := by
  obtain ⟨F,rfl⟩ := x
  have a : Bijective col := u
  let r := Equiv.ofBijective col a
  let : Finite D := Finite.of_surjective col a.2
  let M : C1Link D E3 :=
    ⟨L.curve ∘ r.symm,fun _ => L.periodic _,fun _ => L.smooth _,fun _ => L.immersed _,
      fun i j s t h => by
        obtain ⟨v,w⟩ := L.embedded (r.symm i) (r.symm j) _ _ h
        exact ⟨r.symm.injective v,w⟩⟩
  have k : kind S L col ⊆ kind S M id :=
    kind_relabel (L:=L) (M:=M) (col:=col) (paint:=id) r (fun c => by simp only [M,comp_apply,Equiv.symm_apply_apply]) (fun _ => rfl) S
  obtain ⟨G,g⟩ := k ⟨F,rfl⟩
  obtain ⟨H,h⟩ := k y
  rw [← g,← h] at e ⊢
  exact same_core _ _ e

theorem net_rigid [NeZero n] {v w : C → Fin n → E3} {col : C → D}
    (a : FramedRounding v w ε)
    (x : X ∈ models S (net v col)) (y : Y ∈ models S (net v col))
    (u : names X) (e : canonical X = canonical Y) : X = Y := by
  rw [net_rounded a] at x y
  exact kind_rigid x y u e

theorem chart_pair (L : SphereLink C) (M : SphereLink B) :
    ∃ S : Stereo, S.Positive ∧ L.Avoids S ∧ M.Avoids S := by
  let f := Sum.elim L.curve M.curve
  have x (i : C ⊕ B) : Differentiable ℝ (f i) := by
    cases i with
    | inl i => exact (L.smooth i).differentiable one_ne_zero
    | inr i => exact (M.smooth i).differentiable one_ne_zero
  obtain ⟨p,hp,h⟩ := missing_direction f x (by rw [finrank_euclideanSpace_fin];decide)
  let S := Stereo.atPole p hp
  have l : L.Avoids S := fun c t => (h (.inl c) t).1
  have m : M.Avoids S := fun c t => (h (.inr c) t).1
  rcases S.positive_or_flip with u|u
  · exact ⟨S,u,l,m⟩
  exact ⟨S.flip,u,l.flip,m.flip⟩

end LeanK6.Divisibility.Strands
end

