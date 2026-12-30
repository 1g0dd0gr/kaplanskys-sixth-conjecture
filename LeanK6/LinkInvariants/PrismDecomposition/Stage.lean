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

public import LeanK6.LinkInvariants.PrismDecomposition.Rebracket

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Prism
open CategoryTheory LeanK6.Statements.Links
open Movies Bands Strands LinkApprox LinkPosition Set
open Braiding (Row cells flatten)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C D V : Type} {a b c d : Row C} {A B E F : Ends C}
    {L R h k m x z t u : ℝ} {l r f g : Lineup C} {P Q : Pattern C}

def Stage (L R h k : ℝ) (p : a ⟶ b) (l r : Lineup C) (P : Pattern C) :=
  ∃ F : Raw C a b, movie F = p ∧ Lays L R F h k l r P

variable {p : a ⟶ b}

theorem Stage.seq {q : b ⟶ c} (u : Stage L R h m p l f P) (v : Stage L R m k q f r Q) :
    Stage L R h k (p ≫ q) l r (P ⊔ Q) := by
  obtain ⟨i,rfl,s⟩ := u
  obtain ⟨j,rfl,t⟩ := v
  exact ⟨_,rfl,s.seq t⟩

theorem Stage.idle (t : h < k) (u : Placed L R a l) (v : Placed L R a r) :
    Stage L R h k (𝟙 a) l r (wires h k l r) :=
  ⟨_,rfl,Lays.idle t u v⟩

theorem Stage.identify {q : c ⟶ d} (w : Identifies p q) (u : Stage L R h k p l r P) :
    Stage L R h k q l r P := by cases w; exact u

inductive Cue {C : Type} (x : ℝ) :
    {a b : Row C} → (a ⟶ b) → Lineup C → Lineup C → Prop
  | play {a b : Row C} (e : Step C a b) (s t : ℝ) (u : Depth e s t) :
      Cue x (act e) (entering e x s t) (leaving e x s t)
  | stay (i : Movies.End C) (y : ℝ) : Cue x (𝟙 (pin i)) [(i,x,y)] [(i,x,y)]

theorem center_placed (i : Movies.End C) (z : ℝ)
    (u : Placed L x c l) (v : Placed x R d r) (w : x ∈ Ioo L R) :
    Placed L R (c * pin i * d) (l ++ [(i,x,z)] ++ r) := by
  refine ⟨by simp only [tags_append,u.colors,v.colors,cells_mul];rfl,?_,?_⟩
  · exact ((u.inside.widen le_rfl w.2.le).join (one_placed i z w).inside).join
      (v.inside.widen w.1.le le_rfl)
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨u.order,by simp,?_⟩,v.order,?_⟩
  · intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (u.inside p hp).2
  intro p hp q hq
  rcases List.mem_append.mp hp with a|a
  · exact (u.inside _ a).2.trans (v.inside q hq).1
  obtain rfl := List.mem_singleton.mp a
  exact (v.inside q hq).1

variable {s t : Lineup C}

theorem Cue.stage (u : Cue x p f g) (v : Placed L x c l) (w : Placed x R d r)
    (i : x ∈ Ioo L R) (j : m ∈ Ioo h k)
    (A : Placed L R (c*a*d) s) (B : Placed L R (c*b*d) t) :
    Stage L R h k (Movies.extend c d p) s t
      (wires h m s (l ++ f ++ r) ⊔ wires m k (l ++ g ++ r) t) := by
  cases u with
  | play e y z d =>
    exact ⟨_,rfl,Lays.play (e:=e) A B j ⟨x,y,z,_,_,i,d,v,w,rfl,rfl⟩⟩
  | stay a y =>
    have m := center_placed a y v w i
    rw [extend_id,← Category.id_comp (𝟙 (c * pin a * d))]
    exact (Stage.idle j.1 A m).seq (Stage.idle j.2 m B)

end LeanK6.Divisibility.Prism
end

