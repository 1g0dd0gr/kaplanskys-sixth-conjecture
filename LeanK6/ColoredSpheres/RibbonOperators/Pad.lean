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

public import LeanK6.ColoredSpheres.RibbonOperators.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Appending idle strands to disk braids -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids
variable {m n : ℕ} (h : m ≤ n)

def pad : Disk m →* Disk n :=
  (show Relations m (fun i => if i+1 < m then gen n i else 1) from
    { small := fun i hi => ite_eq_right (by omega)
      far := by
        intro i j hij
        split_ifs <;> first | exact (relations n).far i j hij | simp
      three := by
        intro i hi
        rw [ite_eq_left (show i+1 < m by omega),ite_eq_left (show i+1+1 < m by omega)]
        exact (relations n).three i (by omega) }).lift

theorem pad_gen (i : ℕ) (hi : i+1 < m) : pad h (gen m i) = gen n i := by
  rw [pad,Relations.lift_gen,ite_eq_left hi]

theorem pad_over (l t : ℕ) (hl : l+t < m) : pad h (over m l t) = over n l t := by
  induction t generalizing l with
  | zero => simp [over]
  | succ t ih => rw [over,map_mul,pad_gen h l (by omega),ih (l+1) (by omega),over]

theorem pad_under (l t : ℕ) (hl : l+t < m) : pad h (under m l t) = under n l t := by
  induction t generalizing l with
  | zero => simp [under]
  | succ t ih => rw [under,map_mul,pad_gen h l (by omega),ih (l+1) (by omega),under]

theorem pad_twist (l t : ℕ) (hl : l+t ≤ m) : pad h (twist m l t) = twist n l t := by
  induction t generalizing l with
  | zero => simp [twist]
  | succ t ih => rw [twist,map_mul,map_mul,pad_under h l t (by omega),pad_over h l t (by omega),
      ih (l+1) (by omega),twist]

end LeanK6.ColoredSpheres.Braid.DiskBraids
