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

public import LeanK6.LinkInvariants.FramingMotion.Count

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open LeanK6.Divisibility.Regularization (linear_root)

variable {n : ℕ} [NeZero n]

def tilt (v : Fin n → E3) (z : ℝ) : ℝ :=
  ∏ k, if horizontalAt v k 2 = 0 then 1 else (z - horizontalAt v k 2) ^ 2

theorem continuous_tilt (v : Fin n → E3) : Continuous (tilt v) := by
  unfold tilt
  apply continuous_finsetProd
  intro k _
  by_cases hz : horizontalAt v k 2 = 0 <;> simp only [hz,↓reduceIte] <;> fun_prop

theorem tilt_pos (v : Fin n → E3) : 0 < tilt v 0 := by
  unfold tilt
  apply Finset.prod_pos
  intro k _
  split
  · exact one_pos
  · next h => exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))

theorem tilt_zero {v : Fin n → E3} {k : Fin n} (hz : horizontalAt v k 2 ≠ 0) :
    tilt v (horizontalAt v k 2) = 0 := by
  unfold tilt
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hz])

theorem admissible_tilt {v : Fin n → E3} (hv : NoFlat v) (t : ℝ) :
    Admissible (tilt v) (roundedDirection v t) := by
  rw [roundedDirection_cell,index_pred]
  generalize vertexIndex n (cell n t) = k
  have hm := cornerTime_maps
    (show Int.fract ((n : ℝ) * t) ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  intro hy
  rw [blend_apply] at hy
  have hu := ((linear_root (hv.ne (k-1)) (hv.ne k) hm).mp hy).2
  rw [hu]
  change (horizontalAt v k 2 = 0 → 0 < tilt v (horizontalAt v k 2)) ∧
    (horizontalAt v k 2 ≠ 0 → tilt v (horizontalAt v k 2) = 0)
  exact ⟨fun hz => by rw [hz]; exact tilt_pos _, fun hz => tilt_zero hz⟩

theorem Admissible.congr {c : ℝ → ℝ} {d e : E3} (hd : Admissible c d)
    (hy : e 1 = d 1) (hz : e 2 = d 2) : Admissible c e := by
  unfold Admissible
  rw [hy, hz]
  exact hd

theorem Admissible.zero {d : E3} (h : d 1 = 0 → d 2 ≠ 0) :
    Admissible (fun _ => 0) d := fun hy => ⟨fun hz => (h hy hz).elim,fun _ => rfl⟩

end LeanK6.Divisibility.FramingMotion
