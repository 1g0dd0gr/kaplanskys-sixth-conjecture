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

public import LeanK6.LinkInvariants.DiagramRefinement.Clock

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

open Function

theorem clock_periodic {f : ℝ → E} (p : Periodic f 1) (n m : ℕ) [NeZero n] [NeZero m] :
    Periodic (f ∘ clock n m) 1 := fun t => by rw [comp_apply,clock_add,p,comp_apply]

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem refined_pair (v w : Fin n → E) (m : ℕ) [NeZero m] :
    roundedDirection (divide v m) = roundedDirection v ∘ clock n m ∧
    roundedField (divide w m) = roundedField w ∘ clock n m := by
  have g (k : Fin n) (j : Fin m) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      let t := (((joint k j).val + r)/((n*m : ℕ) : ℝ))
      roundedDirection (divide v m) t = roundedDirection v (clock n m t) ∧
      roundedField (divide w m) t = roundedField w (clock n m t) := by
    obtain ⟨a,b,c⟩ := timed j (Ico_subset_Icc_self hr)
    obtain ⟨d,e⟩ := rounded_interval (divide v m) (divide w m) (joint k j) (Ico_subset_Icc_self hr)
    obtain ⟨f,u⟩ := rounded_interval v w k a
    dsimp only
    rw [d,e,clock_joint k j hr,f,u,b,c,divide_edge,divide_velocity]
    refine ⟨?_,rfl⟩
    by_cases h : j = 0
    · rw [h,joint_pred,divide_velocity,ite_eq_left rfl]
    rw [joint_previous _ h,divide_velocity,ite_eq_right h,blend_self,blend_one]
  exact ⟨periodic_check (n:=n) (m:=m) (periodic_roundedDirection _)
    (clock_periodic (periodic_roundedDirection _) _ _) (fun k j r hr => (g k j r hr).1),
    periodic_check (n:=n) (m:=m) (periodic_roundedField _)
    (clock_periodic (periodic_roundedField _) _ _) (fun k j r hr => (g k j r hr).2)⟩

theorem refined_direction (v : Fin n → E) (m : ℕ) [NeZero m] :
    roundedDirection (divide v m) = roundedDirection v ∘ clock n m := (refined_pair v v m).1

end

theorem wind_comp {z : ℝ → ℂ} {g : ℝ → ℝ} {k : ℤ}
    (h : HasWinding z k) (a : Continuous g) (b : ∀ t, g (t+1) = g t+1) :
    HasWinding (z ∘ g) k := by
  obtain ⟨p,hp,f,u⟩ := h
  exact ⟨p ∘ g,hp.comp a,fun t => f _,fun t => by rw [comp_apply,b,u,comp_apply]⟩

def subdivide (m : ℕ) (p : MeshState C n) : MeshState C (n*m) :=
  (fun c => divide (p.1 c) m, fun c => divide (p.2 c) m)

omit [NeZero n] in
theorem lower_bound (hn : 3 ≤ n) (m : ℕ) [NeZero m] : 3 ≤ n*m :=
  hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos m))

variable {p : MeshState C n}

theorem divide_ok (a : Admissible p) (m : ℕ) [NeZero m] : Admissible (subdivide m p) := by
  refine ⟨lower_bound a.count m,?_,?_⟩
  · simpa only [subdivide,polygon_divide] using (show Embedded
      (fun c => polygonFin (p.1 c)) from a.embedded)
  intro c t
  obtain ⟨f,g⟩ := refined_pair (p.1 c) (p.2 c) m
  simp only [subdivide,f,g,Function.comp_apply]
  exact a.framed c _

def Directed (p : MeshState C n) : Prop :=
  ∀ c, RegularDirection (roundedDirection (p.1 c))

theorem divide_directed (h : Directed p) (m : ℕ) [NeZero m] :
    Directed (subdivide m p) := by
  intro c
  refine ⟨continuous_roundedDirection _,periodic_roundedDirection _,?_⟩
  intro t
  simp only [subdivide,refined_direction,Function.comp_apply]
  exact (h c).nonvertical _

theorem divide_turns (h : Directed p) (a : Admissible p) (m : ℕ) [NeZero m] :
    countTurns (subdivide m p).1 (subdivide m p).2 = countTurns p.1 p.2 := by
  funext c
  have g := (h c).hasWinding (V:=roundedField (p.2 c))
    ⟨continuous_roundedField _,periodic_roundedField _,a.framed c⟩
  obtain ⟨f,u⟩ := refined_pair (p.1 c) (p.2 c) m
  simp only [countTurns,subdivide,f,u]
  exact (wind_comp g (clock_continuous n m) (clock_add n m)).winding_eq

end LeanK6.Divisibility.Refinement
end

