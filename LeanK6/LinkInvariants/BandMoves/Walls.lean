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

public import LeanK6.LinkInvariants.BandMoves.Divide

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

variable {l r f g : Lineup C} {P Q : Pattern C} {i j : End C} {u v : Loc} {b₀ : Bool}

theorem Within.widen (w : Within L R l) (h : x ≤ L) (k : R ≤ y) : Within x y l :=
  fun _ u => ⟨h.trans_lt (w _ u).1,(w _ u).2.trans_le k⟩

theorem Within.join (u : Within L R l) (v : Within L R r) : Within L R (l ++ r) := by
  intro p h
  exact (List.mem_append.mp h).elim (u p) (v p)

theorem Placed.widen (w : Placed L R a l) (h : x ≤ L) (k : R ≤ y) : Placed x y a l :=
  ⟨w.colors,w.inside.widen h k,w.order⟩

theorem Placed.join (u : Placed L m a l) (v : Placed m R b r) (t : m ∈ Ioo L R) :
    Placed L R (a*b) (l ++ r) := by
  refine ⟨by rw [tags_append,cells_mul,u.colors,v.colors],?_,?_⟩
  · exact (u.inside.widen le_rfl t.2.le).join (v.inside.widen t.1.le le_rfl)
  exact List.pairwise_append.mpr
    ⟨u.order,v.order,fun i p j q => (u.inside i p).2.trans (v.inside j q).1⟩

theorem Placed.move (u : Placed L R a l) (w : Placed x y a r)
    (b : s ∈ Icc (0:ℝ) 1) : Placed (blend L x s) (blend R y s) a (mix s l r) := by
  have e := u.colors.trans w.colors.symm
  refine ⟨(tags_mix e _).trans u.colors,?_,?_⟩
  · obtain ⟨_,_,_,_,rfl,rfl⟩ := rows_of_tags e
    rw [mix_row]
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨blend_lt (u.inside.of_row i).1 (w.inside.of_row i).1 b,
      blend_lt (u.inside.of_row i).2 (w.inside.of_row i).2 b⟩
  · have h := u.widen (min_le_left L x) (le_max_left R y)
    have k := w.widen (min_le_right L x) (le_max_right R y)
    exact (h.mix_in k b).order

theorem place (t : L < R) (a : Row C) : ∃ l : Lineup C, Placed L R a l := by
  induction a using Braiding.rows generalizing L with
  | empty => exact ⟨_,placed_empty ..⟩
  | cons i o y ih =>
    obtain ⟨x,u,v⟩ := exists_between t
    obtain ⟨l,h⟩ := ih v
    refine ⟨((i,o),x,0)::l,?_,?_,?_⟩
    · rw [tags_cons,h.colors];rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|q
      · exact ⟨u,v⟩
      exact h.inside.widen u.le le_rfl p q
    exact List.pairwise_cons.mpr ⟨fun p hp => (h.inside p hp).1,h.order⟩

def AtX (x : ℝ) (l : Lineup C) : Prop := ∀ p ∈ l, p.2.1 = x

theorem AtX.inside (a : AtX x l) (h : x ∈ Ioo L R) : Within L R l :=
  fun _ u => (a _ u).symm ▸ h

theorem AtX.gentle (a : AtX x l) : Gentle l := by
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    exact List.pairwise_cons.mpr
      ⟨fun q h => le_of_eq ((a _ (.head _)).trans (a _ (.tail _ h)).symm),
      ih (fun _ v => a _ (.tail _ v))⟩

theorem AtX.between (w : AtX x f) (u : Placed L x a l) (v : Placed x R b r) :
    Gentle (l ++ f ++ r) := by
  refine List.pairwise_append.mpr ⟨?_,v.order.gentle,?_⟩
  · exact List.pairwise_append.mpr ⟨u.order.gentle,w.gentle,
      fun p i q j => ((u.inside _ i).2.trans_eq (w q j).symm).le⟩
  · intro p i q j
    rcases List.mem_append.mp i with d|d
    · exact ((u.inside _ d).2.trans (v.inside _ j).1).le
    exact ((w p d).trans_lt (v.inside _ j).1).le

end LeanK6.Divisibility.Bands
end

