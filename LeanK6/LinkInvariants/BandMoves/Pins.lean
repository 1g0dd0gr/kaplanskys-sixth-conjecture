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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Moves
public import LeanK6.LinkInvariants.Strands.Deform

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

abbrev Loc := ℝ × ℝ
abbrev Post (C : Type) := End C × Loc
abbrev Lineup (C : Type) := List (Post C)

def lift (h : ℝ) (p : Loc) : E3 := !₂[p.1,h,p.2]
def spot (p : E3) : Loc := (p 0,p 2)

@[simp] theorem lift_zero (h : ℝ) (a : Loc) : lift h a 0 = a.1 := rfl
@[simp] theorem lift_one (h : ℝ) (a : Loc) : lift h a 1 = h := rfl
@[simp] theorem lift_two (h : ℝ) (a : Loc) : lift h a 2 = a.2 := rfl
@[simp] theorem spot_lift (h : ℝ) (a : Loc) : spot (lift h a) = a := rfl
@[simp] theorem lift_spot (p : E3) : lift (p 1) (spot p) = p := by
  ext i;fin_cases i <;> rfl

theorem eq_pt (a : p 1 = q 1) (b : spot p = spot q) : p = q :=
  (lift_spot p).symm.trans (by rw [a,b,lift_spot])

@[fun_prop] theorem continuous_lift [TopologicalSpace I] {y : I → ℝ} {u : I → Loc}
    (a : Continuous y) (b : Continuous u) : Continuous (fun i => lift (y i) (u i)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact b.fst
  · exact a
  exact b.snd

theorem blend_lift (h k : ℝ) (a b : Loc) (s : ℝ) :
    blend (lift h a) (lift k b) s = lift (blend h k s) (blend a b s) := by
  ext i;fin_cases i <;> rfl

theorem blend_real (a b s : ℝ) : blend a b s = (1-s)*a+s*b := rfl

theorem blend_strict (i : h < k) (a : s ∈ Ioo (0:ℝ) 1) :
    blend h k s ∈ Ioo h k := by
  rw [blend_real]
  constructor <;> nlinarith [a.1,a.2]

theorem blend_lt (i : h < k) (j : x < y) (a : s ∈ Icc (0:ℝ) 1) :
    blend h x s < blend k y s := by
  rw [blend_real,blend_real]
  rcases a.1.eq_or_lt with b|b
  · subst s;simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left i.le (sub_nonneg.mpr a.2))
    (mul_lt_mul_of_pos_left j b)

theorem blend_le (i : h ≤ k) (j : x ≤ y) (a : s ∈ Icc (0:ℝ) 1) :
    blend h x s ≤ blend k y s :=
  add_le_add (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr a.2)) (mul_le_mul_of_nonneg_left j a.1)

theorem blend_in (a : h ∈ Ioo L R) (b : k ∈ Ioo L R) (c : s ∈ Icc (0:ℝ) 1) :
    blend h k s ∈ Ioo L R := by
  constructor
  · simpa only [blend_self] using blend_lt a.1 b.1 c
  simpa only [blend_self] using blend_lt a.2 b.2 c

def tags (l : Lineup C) := l.map Prod.fst

def Within (L R : ℝ) (l : Lineup C) := ∀ p ∈ l, p.2.1 ∈ Ioo L R

def Rising (l : Lineup C) : Prop := l.Pairwise (fun p q => p.2.1 < q.2.1)

def Gentle (l : Lineup C) : Prop := l.Pairwise (fun p q => p.2.1 ≤ q.2.1)

structure Placed (L R : ℝ) (a : Row C) (l : Lineup C) : Prop where
  colors : tags l = cells a
  inside : Within L R l
  order : Rising l

variable {l r f g : Lineup C}

theorem Rising.gentle (e : Rising l) : Gentle l := List.Pairwise.imp (fun h => le_of_lt h) e

@[simp] theorem tags_nil : tags (C:=C) [] = [] := rfl

@[simp] theorem tags_cons (p : Post C) (l : Lineup C) : tags (p::l) = p.1 :: tags l := rfl

@[simp] theorem tags_append (l r : Lineup C) : tags (l ++ r) = tags l ++ tags r := List.map_append

@[simp] theorem cells_empty : cells (1 : Row C) = [] := rfl

@[simp] theorem cells_mul (a b : Row C) : cells (a*b) = cells a ++ cells b := a.app _

@[simp] theorem cells_pin (i : End C) : cells (pin i) = [i] := rfl

theorem Placed.empty (e : Placed L R 1 l) : l = [] := by
  have h := e.colors
  simpa [tags] using h

theorem placed_empty (C : Type) (L R : ℝ) : Placed L R (1 : Row C) [] :=
  ⟨rfl,fun _ h => (List.not_mem_nil h).elim,.nil⟩

end LeanK6.Divisibility.Bands
end

