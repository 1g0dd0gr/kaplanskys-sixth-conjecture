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

public import LeanK6.LinkInvariants.ColorExpansion.Edges
public import LeanK6.LinkInvariants.ColorExpansion.Enumerate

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

open Spatial LinkApprox
variable [Finite V] {m : ℕ} [NeZero m] {z : V → Fin m → E3}
    (p : Polygon z) (a : V → D) (w : V → ℤ)

abbrev Assignment := ∀ v : V, (S (a v)).copies.base

def select (j : Assignment S a) (v : V) : Copies S := ⟨a v,j v⟩

def colors (j : Assignment S a) (v : V) : Fin n := (S (a v)).color (j v)

omit [Finite V] in
theorem select_bijective (g : V → Copies S) (h : old S ∘ g = a) :
    ∃! j, select S a j = g := by
  subst a
  refine ⟨fun v => (g v).2,rfl,fun j e => funext fun v => ?_⟩
  exact eq_of_heq (Sigma.mk.inj (congrFun e v)).2

def colorLift (j : Assignment S a) : Lift S (p.adjust a w) () () :=
  ⟨p.adjust (select S a j) w,twist_tint (p.swept.twist a w)
    (p.swept.twist (select S a j) w) (fun _ => rfl)⟩

theorem colorLift_bijective : Function.Bijective (colorLift S p a w) := by
  constructor
  · intro i j e
    have v : select S a i = select S a j :=
      adjust_injective p w (congrArg Subtype.val e)
    exact (select_bijective S a (select S a j) rfl).unique v rfl
  rintro ⟨q,hq⟩
  obtain ⟨g,y,rfl⟩ := recover_all p a w hq
  obtain ⟨i,rfl,_⟩ := select_bijective S a g y
  exact ⟨i,rfl⟩

theorem colorLift_tint (j : Assignment S a) :
    Tint (atom S) (p.adjust (colors S a j) w) (colorLift S p a w j).val :=
  twist_tint (p.swept.twist (colors S a j) w) (p.swept.twist (select S a j) w) fun _ => rfl

theorem coloring_equiv :
    let f := recolor S (p.adjust a w) () ()
    ∃ e : f.labelings.base ≃ Assignment S a,
      ∀ j, f.diagram j = p.adjust (colors S a (e j)) w := by
  obtain ⟨e,h⟩ := enumerate S (p.adjust a w) () ()
  let r := Equiv.ofBijective _ (colorLift_bijective S p a w)
  refine ⟨e.trans r.symm,fun j => ?_⟩
  have u : r ((e.trans r.symm) j) = e j := r.apply_symm_apply _
  have v := colorLift_tint S p a w ((e.trans r.symm) j)
  change Tint _ _ (r ((e.trans r.symm) j)).val at v
  rw [u] at v
  exact unique_projection (h j) v

end LeanK6.Divisibility.ColorExpansion
end

