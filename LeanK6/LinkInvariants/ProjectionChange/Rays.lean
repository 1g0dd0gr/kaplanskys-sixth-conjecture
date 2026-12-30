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

public import LeanK6.LinkInvariants.ProjectionChange.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Module
variable {S T : Stereo} {x₀ q : E3}

theorem missing_cone [Countable C] (L : C1Link C E3) (p : E3) :
    ∃ v : E3, v ≠ 0 ∧ ∀ c t (r : ℝ), r • (L.curve c t - p) ≠ v := by
  let cone (c : C) (z : ℝ × ℝ) := z.1 • (L.curve c z.2 - p)
  have hd (c : C) : Differentiable ℝ (cone c) := by
    have hc := (L.smooth c).differentiable one_ne_zero
    unfold cone
    fun_prop
  let A : Set E3 := {0} ∪ ⋃ c, range (cone c)
  have hA : dimH A ≤ ↑(finrank ℝ (ℝ × ℝ)) := by
    unfold A
    rw [dimH_union, dimH_singleton, dimH_iUnion]
    exact max_le (by positivity) (iSup_le fun i => (hd i).dimH_range_le)
  have hlt : finrank ℝ (ℝ × ℝ) < finrank ℝ E3 := by
    simp [E3,finrank_prod]
  obtain ⟨z,hz⟩ := (dense_compl_of_dimH_lt_finrank (hA.trans_lt (Nat.cast_lt.mpr hlt))).nonempty
  exact ⟨z,fun e => hz (Or.inl e),fun c t r e => hz (Or.inr (mem_iUnion.mpr ⟨c,(r,t),e⟩))⟩

def focus (q : E3) (a : ℝ) (x : E3) := q + a • (x-q)

@[simp] theorem focus_zero (q x : E3) : focus q 0 x = q := by simp [focus]
@[simp] theorem focus_one (q x : E3) : focus q 1 x = x := by simp [focus]

theorem focus_inj (q : E3) (p : a ≠ 0) : Injective (focus q a) := by
  intro x y e
  unfold focus at e
  have g : x-q = y-q := smul_right_injective _ p (add_left_cancel e)
  exact sub_left_inj.mp g

theorem avoids_focus {p v x : E3} (u : x ≠ p) (h : ∀ r : ℝ, r • (x-p) ≠ v)
    (a : ℝ) : focus (p+v) a x ≠ p := by
  by_cases e : a = 1
  · simpa [e]
  intro r
  apply h (a/(a-1))
  have m : (a-1) • v = a • (x-p) := by
    calc
      _ = a • (x-p) - (focus (p+v) a x - p) := by unfold focus; module
      _ = _ := by rw [r,sub_self,sub_zero]
  rw [div_eq_inv_mul, mul_smul,← m,inv_smul_smul₀ (sub_ne_zero.mpr e)]

theorem common_focus [Countable C] {L : SphereLink C} (p : L.Avoids S) (q : L.Avoids T) :
    ∃ v : E3, S.back v ≠ T.pole ∧
      ∀ i t (r : ℝ), S.back (focus v r ((L.project S p).curve i t)) ≠ T.pole := by
  by_cases e : S.pole = T.pole
  · exact ⟨0,by rw [← e]; exact S.back_ne_pole _,fun _ _ _ => by rw [← e]; exact S.back_ne_pole _⟩
  let x := S.forward T.pole
  have w : S.back x = T.pole := S.back_forward T.unit (Ne.symm e)
  obtain ⟨v,h,u⟩ := missing_cone (L.project S p) x
  have g (i : C) (t : ℝ) : (L.project S p).curve i t ≠ x :=
    fun m => q i t (((L.back_project S p i t).symm.trans (congrArg S.back m)).trans w)
  rw [← w]
  exact ⟨x+v,S.injective_back.ne (by simpa),fun i t r =>
    S.injective_back.ne (avoids_focus (g i t) (u i t) r)⟩

end LeanK6.Divisibility.StereoChange
end

