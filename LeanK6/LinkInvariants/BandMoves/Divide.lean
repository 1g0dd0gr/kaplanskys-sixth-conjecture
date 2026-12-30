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

public import LeanK6.LinkInvariants.BandMoves.Sliding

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

theorem portion_is (p q : E3) (a : h < k) (d : C) (c : C) (x v : E3) :
    line d (blend p q h) (blend p q k) c x v ↔
      d = c ∧ (∃ t ∈ Ico h k, blend p q t = x) ∧ ∃ r : ℝ, 0 < r ∧ r • v = q-p := by
  have e : blend p q k - blend p q h = (k-h) • (q-p) := by unfold blend;module
  have f (t : ℝ) : blend (blend p q h) (blend p q k) t = blend p q (h+t*(k-h)) := by
    unfold blend;module
  have m := sub_pos.mpr a
  simp only [line,e,f]
  constructor
  · rintro ⟨r,⟨t,u,rfl⟩,b,hb,j⟩
    refine ⟨r,⟨_,⟨le_add_of_nonneg_right (mul_nonneg u.1 m.le),?_⟩,rfl⟩,
      b/(k-h),div_pos hb m,?_⟩
    · nlinarith [u.2]
    rw [div_eq_inv_mul,mul_smul,j,inv_smul_smul₀ m.ne']
  rintro ⟨r,⟨t,u,rfl⟩,b,hb,j⟩
  refine ⟨r,⟨(t-h)/(k-h),⟨div_nonneg (sub_nonneg.mpr u.1) m.le,
    (div_lt_one m).mpr (sub_lt_sub_right u.2 h)⟩,?_⟩,(k-h)*b,mul_pos m hb,?_⟩
  · rw [div_mul_cancel₀ _ m.ne',add_sub_cancel]
  rw [mul_smul,j]

theorem divide_line (d : C) (p q : E3) (a : s ∈ Ioo (0:ℝ) 1) :
    line d p q = line d p (blend p q s) ⊔ line d (blend p q s) q := by
  funext c x v
  have f := portion_is p q a.1 d c x v
  have g := portion_is p q a.2 d c x v
  rw [blend_zero] at f
  rw [blend_one] at g
  change _ = (_ ∨ _)
  apply propext
  rw [f,g,line]
  constructor
  · rintro ⟨h,⟨t,u,rfl⟩,b⟩
    rcases lt_or_ge t s with i|i
    · exact .inl ⟨h,⟨t,⟨u.1,i⟩,rfl⟩,b⟩
    exact .inr ⟨h,⟨t,⟨i,u.2⟩,rfl⟩,b⟩
  rintro (⟨h,⟨t,u,rfl⟩,b⟩|⟨h,⟨t,u,rfl⟩,b⟩)
  · exact ⟨h,⟨t,⟨u.1,u.2.trans a.2⟩,rfl⟩,b⟩
  exact ⟨h,⟨t,⟨a.1.le.trans u.1,u.2⟩,rfl⟩,b⟩

theorem divide_oriented (i : End C) (p q : E3) (a : s ∈ Ioo (0:ℝ) 1) :
    oriented i p q = oriented i p (blend p q s) ⊔ oriented i (blend p q s) q := by
  rcases i with ⟨d,_|_⟩
  · have w : 1-s ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr a.2,sub_lt_self _ a.1⟩
    have e := divide_line d q p w
    rw [blend_rev,sup_comm] at e
    exact e
  exact divide_line d _ _ a

theorem divide_wires (e : tags l = tags r) (h k : ℝ) (a : s ∈ Ioo (0:ℝ) 1) :
    wires h k l r = wires h (blend h k s) l (mix s l r) ⊔
      wires (blend h k s) k (mix s l r) r := by
  induction l generalizing r with
  | nil =>
    have t := length_eq e
    have d : r = [] := List.length_eq_zero_iff.mp t.symm
    simp [d]
  | cons p l ih =>
    cases r with
    | nil => simp at e
    | cons q r =>
      obtain ⟨_,b⟩ := List.cons.inj e
      rw [mix_cons,wires_cons,wires_cons,wires_cons,divide_oriented p.1 _ _ a,
        blend_lift,ih b]
      change _ = (_ ⊔ _) ⊔ (oriented p.1 _ _ ⊔ _)
      ac_rfl

end LeanK6.Divisibility.Bands
end

