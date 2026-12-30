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

public import LeanK6.LinkInvariants.Limits.Chords

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


theorem grid_velocity (v : Fin n → E3) (j : ℤ) :
    velocity v (vertexIndex n j) = (n : ℝ) •
      (polygonFin v (grid n (j+1)) - polygonFin v (grid n j)) := by
  simp only [velocity,edgeVector,polygonFin,polygon_grid _ (NeZero.pos n),repeatVertices,index_succ]

theorem velocity_pos {v : Fin n → E3} {P : Probe} (j : ℤ)
    (p : StrictMonoOn (P ∘ polygonFin v) (Ioo a b))
    (m : grid n j ∈ Ioo a b) (q : grid n (j+1) ∈ Ioo a b) :
    0 < P (velocity v (vertexIndex n j)) := by
  rw [grid_velocity,map_smul,smul_eq_mul,map_sub]
  exact mul_pos (by exact_mod_cast NeZero.pos n)
    (sub_pos.mpr (p m q (strict_grid n (by omega))))

theorem direction_pos {v : Fin n → E3} {P : Probe} (t : ℝ)
    (p : StrictMonoOn (P ∘ polygonFin v) (Ioo a b))
    (m : grid n (cell n t - 1) ∈ Ioo a b)
    (q : grid n (cell n t) ∈ Ioo a b)
    (d : grid n (cell n t + 1) ∈ Ioo a b) :
    0 < P (roundedDirection v t) := by
  rw [roundedDirection_cell]
  exact positive_blend (velocity_pos _ p m (by simpa using q)) (velocity_pos _ p q d)
    (cornerTime_maps ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)

variable {N : I → ℕ} {T : I → ℝ}

theorem grid_prev (n : ℕ) (j : ℤ) :
    grid n (j-1) = grid n j - 1 / n := by
  simp only [grid,Int.cast_sub,Int.cast_one,sub_div]

theorem tendsto_grid_prev (h : Tendsto N l atTop) (p : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => grid (N i) (cell (N i) (T i)-1)) l (𝓝 t) := by
  simpa only [grid_prev,sub_zero] using (tendsto_grid_cell h p).sub (tendsto_mesh h)

theorem pause_mem (n : ℕ) (t : ℝ) :
    pause n t ∈ Icc (grid n (cell n t)) (grid n (cell n t+1)) := by
  have p := edgeTime_maps (show Int.fract (n*t) ∈ Icc (0 : ℝ) 1 from
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  simp only [pause,grid,Int.cast_add,Int.cast_one]
  exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right p.1) (Nat.cast_nonneg n),
    div_le_div_of_nonneg_right (add_le_add_right p.2 _) (Nat.cast_nonneg n)⟩

theorem tendsto_pause (h : Tendsto N l atTop) (p : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => pause (N i) (T i)) l (𝓝 t) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_grid_cell h p) (tendsto_grid_succ_cell h p)
    (fun _ => (pause_mem ..).1) (fun _ => (pause_mem ..).2)

end LeanK6.Divisibility.LinkLimit
end

