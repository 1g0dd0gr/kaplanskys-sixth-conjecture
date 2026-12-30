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

public import LeanK6.Moduli.MarkedSpheres.Trivializations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable (hm : 2 ≤ m) {C D E : Tree m} {q : Curves m}

theorem change_self (C : Tree m) (a : q ∈ C.locus) (k : Index m) : changeAt hm C C q k = 1 := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [Tree.mem_locus] at a
  rw [← rescale_power hm a a k,rescale_self,one_pow]

theorem change_trans (a : q ∈ C.locus) (b : q ∈ D.locus) (e : q ∈ E.locus) (k : Index m) :
    changeAt hm C D q k * changeAt hm D E q k = changeAt hm C E q k := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [Tree.mem_locus] at a b e
  rw [← rescale_power hm a b k,← rescale_power hm b e k,← rescale_power hm a e k,
    ← mul_pow,rescale_trans hm a b e]

theorem change_ne (a : q ∈ C.locus) (b : q ∈ D.locus) (k : Index m) :
    changeAt hm C D q k ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((change_trans hm a b a k).trans (change_self hm C a k))

theorem change_section (a : q ∈ C.locus) (b : q ∈ D.locus) (k : Index m) :
    changeAt hm C D q k * sectionAt C q k = sectionAt D q k := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [Tree.mem_locus] at a b
  rw [← rescale_power hm a b k,← local_power a k,← local_power b k,← mul_pow,
    rescale_section hm a b]

theorem change_continuous (a : q ∈ C.locus) (b : q ∈ D.locus) (k : Index m) :
    ContinuousAt (fun z => changeAt hm C D z k) q := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  have h := Tree.mem_locus.mp a
  have g := Tree.mem_locus.mp b
  have eq : Filter.map (forget (m:=m) (r:=1)) (𝓝 x) = 𝓝 (forget x) :=
    forget_open.map_nhds_eq ((quotient (m:=m) (r:=1)).continuous.continuousAt)
  rw [ContinuousAt,← eq,tendsto_map'_iff]
  apply ((rescale_continuous hm h g k).pow 1).congr
  filter_upwards [C.vicinity_open.mem_nhds h,D.vicinity_open.mem_nhds g] with y hy gy
  exact rescale_power hm hy gy k

end LeanK6.Divisibility.Moduli
end
