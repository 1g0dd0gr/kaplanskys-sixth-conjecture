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

public import LeanK6.LinkInvariants.Strands.Travel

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

def models (S : Stereo) (P : Pattern D) : Set (Class D) := {X |
  ∃ (C : Type) (_ : Finite C) (f : C → ℝ → E3) (col : C → D),
    Core f ∧ StraightOut f ∧ marks f col = P ∧ X ∈ meaning S f col}

theorem of_marks [Finite C] {f : C → ℝ → E3} (a : Core f) (b : StraightOut f)
    (col : C → D) (S : Stereo) : models S (marks f col) = meaning S f col := by
  ext X
  refine ⟨?_,fun h => ⟨C,inferInstance,f,col,a,b,rfl,h⟩⟩
  rintro ⟨B,e,g,paint,u,v,h,w⟩
  rw [← marked_eq u a v b h S]
  exact w

def shades (σ : Equiv.Perm V) (d : V → D) (c : Loop σ) := d c.out

variable {d : V → D}

theorem zpow_color (p : ∀ i, d (σ i) = d i) (k : ℤ) (i : V) : d ((σ^k) i) = d i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,p,h]
  | pred n h =>
    simp only [sub_eq_add_neg,add_comm (-(n:ℤ)),zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
    exact (p _).symm.trans (by simpa using h)

theorem color_loop (p : ∀ i, d (σ i) = d i) (i : V) : shades σ d (loop σ i) = d i := by
  obtain ⟨k,q⟩ := (loop_eq σ _ _).mp (loop_out (loop σ i))
  exact (zpow_color p k _).symm.trans (congrArg d q)

variable [Finite V]

theorem step_onto (σ : Equiv.Perm V) (i : V) (u : s ∈ Ico (0:ℝ) 1) :
    ∃ t, step (loop σ i) t = i ∧ Int.fract (steps (loop σ i)*t) = s := by
  obtain ⟨k,q⟩ := (loop_eq σ _ _).mp (loop_out (loop σ i))
  refine ⟨(s+k) / steps (loop σ i),?_⟩
  rw [step,mul_div_cancel₀ _ (steps_pos _).ne',Int.floor_add_intCast,
    Int.floor_eq_zero_iff.mpr u,zero_add,Int.fract_add_intCast,Int.fract_eq_self.mpr u]
  exact ⟨q,rfl⟩

omit [Finite V] in
theorem track_eval (x : V → E3) (c : Loop σ) (t : ℝ) :
    track σ x c t =
      blend (x (step c t)) (x (σ (step c t))) (Int.fract (steps c * t)) := rfl

theorem track_marks (p : ∀ i, d (σ i) = d i) (x : V → E3) :
    marks (track σ x) (shades σ d) = drawing x (x ∘ σ) d := by
  funext c y w
  apply propext
  constructor
  · rintro ⟨i,t,rfl,rfl,h⟩
    exact ⟨step i t,zpow_color p _ _,⟨_,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,rfl⟩,
      (starts_iff _ _ _ _).mp h⟩
  rintro ⟨i,rfl,⟨s,e,rfl⟩,h⟩
  obtain ⟨t,u,v⟩ := step_onto σ i e
  refine ⟨loop σ i,t,color_loop p i,?_,(starts_iff _ _ _ _).mpr ?_⟩
  · rw [track_eval,u,v];rfl
  rw [u]
  exact h

theorem model_eq {x : V → E3} (h : Clear x (x ∘ σ)) (p : ∀ i, d (σ i) = d i)
    (S : Stereo) : models S (drawing x (x ∘ σ) d) = meaning S (track σ x) (shades σ d) := by
  rw [← track_marks p]
  exact of_marks (track_core h) (track_straight _ _) _ _

end LeanK6.Divisibility.Strands
end

