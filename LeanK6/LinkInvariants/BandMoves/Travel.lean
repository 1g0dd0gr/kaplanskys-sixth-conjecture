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

public import LeanK6.LinkInvariants.BandMoves.Scatter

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

variable {n : ℕ} {d₀ : Fin n → End C} {X Y : Fin n → Loc} {ε : Bool} {i j : Fin n}
    {e : C}

def node (ε : Bool) (h k : ℝ) (d : Fin n → End C) (u v : Fin n → Loc) (i : Fin n) : E3 :=
  if (d i).2 = ε then lift h (u i) else lift k (v i)

def progress (ε : Bool) (i : End C) (s : ℝ) := if i.2 = ε then s else 1-s

theorem progress_inj (ε : Bool) (i : End C) : Function.Injective (progress ε i) := by
  intro s t w
  unfold progress at w
  split at w <;> linarith

theorem progress_mem (ε : Bool) (i : End C) (a : s ∈ Ico (0:ℝ) 1) :
    progress ε i s ∈ Icc (0:ℝ) 1 := by
  unfold progress
  split <;> constructor <;> linarith [a.1,a.2]

theorem progress_zero (a : s ∈ Ico (0:ℝ) 1) {i : End C} (b : progress ε i s = 0) :
    s = 0 ∧ i.2 = ε := by
  unfold progress at b
  split at b
  · exact ⟨b,by assumption⟩
  linarith [a.2]

theorem progress_one (a : s ∈ Ico (0:ℝ) 1) {i : End C} (b : progress ε i s = 1) :
    s = 0 ∧ i.2 = !ε := by
  unfold progress at b
  split at b
  · linarith [a.2]
  rename_i t
  exact ⟨by linarith,by cases ε <;> cases h : i.2 <;> simp_all⟩

theorem blend_rev (p q : E3) (s : ℝ) : blend q p (1-s) = blend p q s := by
  unfold blend
  rw [sub_sub_cancel,add_comm]

theorem along (ε : Bool) (h k : ℝ) (d : Fin n → End C) (u v : Fin n → Loc) (i) (s : ℝ) :
    blend (node ε h k d u v i) (node (!ε) h k d u v i) s =
      lift (blend h k (progress ε (d i) s)) (blend (u i) (v i) (progress ε (d i) s)) := by
  rw [← blend_lift]
  cases ε <;> cases o : (d i).2 <;> simp [node,progress,o,blend_rev]

theorem level_inj (a : h < k) : Function.Injective (blend h k) := by
  intro s t e
  apply mul_right_cancel₀ (sub_pos.mpr a).ne'
  rw [blend_real,blend_real] at e
  linarith

theorem Safe.clear (g : Safe L R (rowOf d₀ X) (rowOf d₀ Y)) (a : h < k) (ε : Bool) :
    Strands.Clear (node ε h k d₀ X Y) (node (!ε) h k d₀ X Y) := by
  intro i j s t l r e
  rw [along,along] at e
  have b := level_inj a (congrArg (fun p : E3 => p 1) e)
  have w := congrArg spot e
  rw [spot_lift,spot_lift,← b] at w
  suffices u : i = j by subst j; exact ⟨rfl,progress_inj _ _ b⟩
  rcases (progress_mem ε (d₀ i) l).1.eq_or_lt with z|z
  · rw [← z,blend_zero,blend_zero] at w
    exact g.bottom.inj ((progress_zero l z.symm).2.trans
      (progress_zero r (z.trans b).symm).2.symm) w
  rcases (progress_mem ε (d₀ i) l).2.eq_or_lt with y|y
  · rw [y,blend_one,blend_one] at w
    exact g.top.inj ((progress_one l y).2.trans (progress_one r (b.symm.trans y)).2.symm) w
  exact g.openPart.inj ⟨z,y⟩ w

end LeanK6.Divisibility.Bands
end

