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

public import LeanK6.LinkInvariants.ColorExpansion.Choices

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

theorem forward_assoc (π : C → D) (a b c : Ends D) : Forward π (.assoc a b c) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,_,_,i,j,k⟩ := p.assoc_inv
  cases i; cases j; cases k
  obtain ⟨_,_,_,_,_,_,i,j,k⟩ := q.assoc_inv
  cases i; cases j; cases k
  exact ⟨rfl,HEq.rfl⟩

theorem forward_left (π : C → D) (a : Ends D) : Forward π (.left a) := by
  intro A B E s t p q
  obtain ⟨_,_,i,j,k⟩ := p.left_inv
  cases i; cases j; cases k
  obtain ⟨_,_,i,j,k⟩ := q.left_inv
  cases i; cases j; cases k
  exact ⟨rfl,HEq.rfl⟩

theorem forward_right (π : C → D) (a : Ends D) : Forward π (.right a) := by
  intro A B E s t p q
  obtain ⟨_,_,i,j,k⟩ := p.right_inv
  cases i; cases j; cases k
  obtain ⟨_,_,i,j,k⟩ := q.right_inv
  cases i; cases j; cases k
  exact ⟨rfl,HEq.rfl⟩

theorem forward_rightInv (π : C → D) (a : Ends D) : Forward π (.rightInv a) := by
  intro A B E s t p q
  obtain ⟨_,_,i,j,k⟩ := p.rightInv_inv
  cases i; cases j; cases k
  obtain ⟨_,_,i,j,k⟩ := q.rightInv_inv
  cases i; cases j; cases k
  exact ⟨rfl,HEq.rfl⟩

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon Colors

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {δ : Fin n → ℕ} {N : D → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K δ} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    (S : ∀ i, Summands ρ (P i))

variable {f : Tangle D a b} {i : Index S a} {j : Index S b}

theorem enumerates_none (h : Lift S f i j → False) :
    Enumerates S f i j Colorings.none := by
  let e : Empty ≃ Lift S f i j := ⟨Empty.elim,fun t => (h t).elim,
    fun x => x.elim,fun t => (h t).elim⟩
  exact ⟨e,fun x => Empty.elim x⟩

theorem enumerates_one {t : Tangle (Copies S) (detailed S a i) (detailed S b j)}
    {g : Tangle (Fin n) (simple S a i) (simple S b j)}
    (u : Fixed (old S) f) (v : Tint (old S) f t) (w : Tint (atom S) g t) :
    Enumerates S f i j (Colorings.one g) := by
  let m : Unit → Lift S f i j := fun _ => ⟨t,v⟩
  have h : Function.Bijective m := ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun y => ⟨(),Subtype.ext (u v y.2)⟩⟩
  exact ⟨Equiv.ofBijective m h,fun _ => w⟩

theorem enumerates_match (f : Tangle D a b) (i : Index S a) (j k : Index S b)
    (t : Tangle (Copies S) (detailed S a i) (detailed S b k))
    (g : Tangle (Fin n) (simple S a i) (simple S b k))
    (u : Forward (old S) f) (v : Tint (old S) f t) (w : Tint (atom S) g t) :
    Enumerates S f i j (matchEnd S k g j) := by
  rw [matchEnd]
  split
  · next h =>
    subst j
    exact enumerates_one S u.fixed v w
  · next h =>
    apply enumerates_none
    exact fun r => h (distinct S b (u v r.2).1)


theorem same_copy {w : D} {i j : (S w).copies.base} {x : Copies S} {m o : Bool}
    (e : Ends.beside (.strand (⟨w,i⟩ : Copies S) m) (.strand ⟨w,j⟩ o) =
      Ends.beside (.strand x m) (.strand x o)) : i = j := by
  obtain ⟨u,v⟩ := Ends.beside.inj e
  exact eq_of_heq (Sigma.mk.inj ((Ends.strand.inj u).1.trans (Ends.strand.inj v).1.symm)).2

theorem enumerates_cup (w : D) (o : Bool) (i j : (S w).copies.base) :
    Enumerates S (.cup w o) () (i,j) (cups S w o i j) := by
  unfold cups
  split
  · next h =>
    subst j
    exact enumerates_one S (Backward.fixed (Backward.cup _ _ _))
      (.cup (⟨w,i⟩ : Copies S) w o rfl) (.cup _ _ _ rfl)
  · next h =>
    apply enumerates_none
    intro t
    obtain ⟨_,_,_,e,_⟩ := t.2.cup_inv
    exact h (same_copy S e)

theorem enumerates_cap (w : D) (o : Bool) (i j : (S w).copies.base) :
    Enumerates S (.cap w o) (i,j) () (caps S w o i j) := by
  unfold caps
  split
  · next h =>
    subst j
    exact enumerates_one S (Forward.fixed (Forward.cap _ _ _))
      (.cap (⟨w,i⟩ : Copies S) w o rfl) (.cap _ _ _ rfl)
  · next h =>
    apply enumerates_none
    intro t
    obtain ⟨_,_,e,_,_⟩ := t.2.cap_inv
    exact h (same_copy S e)

end LeanK6.Divisibility.ColorExpansion
end

