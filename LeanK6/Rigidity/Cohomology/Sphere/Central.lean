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

public import LeanK6.ColoredSpheres.RibbonOperators.Nested
public import LeanK6.ColoredSpheres.RibbonOperators.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Puncture.Forget
open LeanK6.ColoredSpheres.Braid DiskBraids
theorem full_central {m : ℕ} (g : Disk m) : Commute (twist m 0 m) g := by
  induction g using disk_induction with
  | one => exact Commute.one_right _
  | atom i =>
    by_cases hi : i+1 < m
    · exact commute_twist_gen (by omega) (by omega) (by omega)
    rw [(relations m).small i (by omega)]
    exact Commute.one_right _
  | inv _ ih => exact ih.inv_right
  | mul _ _ hh hg => exact hh.mul_right hg

end LeanK6.PeriodMaps.Puncture.Forget
