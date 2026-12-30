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

public import LeanK6.LinkInvariants.Limits.Chart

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


theorem strict_grid (n : ℕ) [NeZero n] : StrictMono (grid n) := by
  have p : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  exact fun i j h => (div_lt_div_iff_of_pos_right p).mpr (Int.cast_lt.mpr h)

theorem test_along {P : Probe} {v w : E3} (p : P v < P w) (e : r < t) :
    P (blend v w r) < P (blend v w t) := by
  rw [test_blend,test_blend]
  nlinarith only [mul_pos (sub_pos.mpr e) (sub_pos.mpr p)]

theorem secant_test {P : Probe} {f : ℝ → E3} (n : ℕ) [NeZero n]
    (h : StrictMonoOn (P ∘ f) (Ioo a b))
    (l : a < grid n (cell n c)) (q : grid n (cell n d + 1) < b) :
    StrictMonoOn (P ∘ secant f n) (Ioo c d) := by
  have m (i : ℤ) (g : cell n c ≤ i) (k : i ≤ cell n d+1) : grid n i ∈ Ioo a b :=
    ⟨l.trans_le (grid_mono _ g),(grid_mono _ k).trans_lt q⟩
  have v (s : ℝ) (p : s ∈ Ioo c d) :
      grid n (cell n s) ∈ Ioo a b ∧ grid n (cell n s + 1) ∈ Ioo a b ∧
      P (f (grid n (cell n s))) < P (f (grid n (cell n s + 1))) := by
    have u := cell_mono n p.1.le
    have w := cell_mono n p.2.le
    have r := m (cell n s) u (by omega)
    have z := m (cell n s + 1) (by omega) (by omega)
    exact ⟨r,z,h r z (strict_grid n (by omega))⟩
  intro s hs t ht e
  obtain ⟨_,is,j⟩ := v s hs
  obtain ⟨it,_,k⟩ := v t ht
  change P (blend (f (grid n (cell n s))) (f (grid n (cell n s + 1))) (Int.fract (n*s))) <
    P (blend (f (grid n (cell n t))) (f (grid n (cell n t + 1))) (Int.fract (n*t)))
  rcases (cell_mono n e.le).eq_or_lt with g|g
  · rw [← g]
    apply test_along j
    unfold LinkApprox.cell at g
    rw [Int.fract,Int.fract,g]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left e (show (0:ℝ) < n by exact_mod_cast NeZero.pos n)) _
  have w := h.monotoneOn is it (grid_mono n (show cell n s + 1 ≤ cell n t by omega))
  have u := test_along j (Int.fract_lt_one (n*s))
  rw [blend_one] at u
  apply lt_of_lt_of_le (u.trans_le w)
  rcases (Int.fract_nonneg (n*t)).eq_or_lt with g|g
  · rw [← g,blend_zero]
    exact le_rfl
  exact le_of_lt (by simpa using test_along k g)

variable {v : E3} {F : I → ℝ → E3} {L : Test} {N : I → ℕ}

theorem Chart.secants (h : Chart L l F t v) (hn : Tendsto N l atTop) :
    Chart L l (fun i => secant (F i) (N i)) t v := by
  obtain ⟨a,b,ht,u⟩ := h
  obtain ⟨c,ac,ct⟩ := exists_between ht.1
  obtain ⟨d,td,db⟩ := exists_between ht.2
  have k := (tendsto_grid_cell hn (tendsto_const_nhds (x:=c))).eventually_const_lt ac
  have f := (tendsto_grid_succ_cell hn (tendsto_const_nhds (x:=d))).eventually_lt_const db
  refine ⟨c,d,⟨ct,td⟩,?_⟩
  filter_upwards [u,tendsto_fst.eventually (k.and f),tendsto_fst.eventually (hn.eventually
    (eventually_gt_atTop 0))] with p g e z
  have : NeZero (N p.1) := ⟨z.ne'⟩
  exact ⟨g.1,g.2.1,secant_test _ g.2.2 e.1 e.2⟩

end LeanK6.Divisibility.LinkLimit
end

