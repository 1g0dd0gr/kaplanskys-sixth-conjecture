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

public import LeanK6.LinkInvariants.BandMoves.Mates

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

def mix (s : ℝ) (l r : Lineup C) : Lineup C :=
  List.zipWith (fun p q => (p.1,blend p.2 q.2 s)) l r

theorem length_eq (a : tags l = tags r) : l.length = r.length := by
  simpa [tags] using congrArg List.length a

@[simp] theorem mix_nil (s : ℝ) : mix s (C:=C) [] [] = [] := rfl

@[simp] theorem mix_cons (s : ℝ) (p q : Post C) (l r : Lineup C) :
    mix s (p::l) (q::r) = (p.1,blend p.2 q.2 s) :: mix s l r := rfl

theorem mix_append (h : tags l = tags r) (f g : Lineup C) (s : ℝ) :
    mix s (l ++ f) (r ++ g) = mix s l r ++ mix s f g :=
  List.zipWith_append (length_eq h)

def rowOf {n : ℕ} (d : Fin n → End C) (u : Fin n → Loc) : Lineup C :=
  List.ofFn fun i => (d i,u i)

variable {n : ℕ} {D₀ : Fin n → End C} {X Y : Fin n → Loc}

@[simp] theorem tags_rowOf (d : Fin n → End C) (u : Fin n → Loc) :
    tags (rowOf d u) = List.ofFn d := by rw [tags,rowOf,List.map_ofFn];rfl

theorem mix_row (s : ℝ) (d : Fin n → End C) (u v : Fin n → Loc) :
    mix s (rowOf d u) (rowOf d v) = rowOf d (fun i => blend (u i) (v i) s) := by
  unfold mix rowOf
  apply List.ext_getElem
  · simp
  intro i e a
  simp [List.getElem_zipWith]

theorem row_of_tags (a : tags l = List.ofFn D₀) : ∃ X, l = rowOf D₀ X := by
  have b : l.length = n := by simpa [tags] using congrArg List.length a
  let z : Fin n → Post C := fun i => l.get (Fin.cast b.symm i)
  have h : l = List.ofFn z := (List.ofFn_get l).symm.trans (List.ofFn_congr b l.get)
  rw [h,tags,List.map_ofFn,List.ofFn_inj] at a
  exact ⟨fun i => (z i).2,by rw [h,← a];rfl⟩

theorem rows_of_tags (a : tags l = tags r) :
    ∃ (n : ℕ) (d : Fin n → End C) (x y : Fin n → Loc), l = rowOf d x ∧ r = rowOf d y := by
  have e := (List.ofFn_get (tags r)).symm
  obtain ⟨x,b⟩ := row_of_tags (a.trans e)
  obtain ⟨y,c⟩ := row_of_tags e
  exact ⟨_,_,x,y,b,c⟩

theorem tags_mix (a : tags l = tags r) (s : ℝ) : tags (mix s l r) = tags l := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := rows_of_tags a
  rw [mix_row,tags_rowOf,tags_rowOf]

theorem mix_ends (a : tags l = tags r) : mix 0 l r = l ∧ mix 1 l r = r := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := rows_of_tags a
  simp only [mix_row,blend_zero,blend_one,and_self]

@[simp] theorem mix_self (l : Lineup C) (s : ℝ) : mix s l l = l := by
  obtain ⟨X,h⟩ := row_of_tags (List.ofFn_get (tags l)).symm
  rw [h,mix_row]
  simp

theorem Within.of_row (a : Within L R (rowOf D₀ X)) (i) : (X i).1 ∈ Ioo L R :=
  a _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem Within.mix_in (u : Within L R l) (w : Within L R r) (a : tags l = tags r)
    (b : s ∈ Icc (0:ℝ) 1) : Within L R (mix s l r) := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := rows_of_tags a
  rw [mix_row]
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact blend_in (u.of_row i) (w.of_row i) b

theorem Placed.mix_in (u : Placed L R a l) (w : Placed L R a r)
    (b : s ∈ Icc (0:ℝ) 1) : Placed L R a (mix s l r) := by
  have e := u.colors.trans w.colors.symm
  refine ⟨(tags_mix e _).trans u.colors,u.inside.mix_in w.inside e b,?_⟩
  obtain ⟨_,_,_,_,rfl,rfl⟩ := rows_of_tags e
  rw [mix_row]
  exact List.pairwise_ofFn.mpr fun _ _ h =>
    blend_lt (List.pairwise_ofFn.mp u.order h) (List.pairwise_ofFn.mp w.order h) b

end LeanK6.Divisibility.Bands
end

