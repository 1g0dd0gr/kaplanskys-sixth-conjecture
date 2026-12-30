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

public import LeanK6.Rigidity.Pentagon.Merge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

variable {β γ : ℕ → ℕ} {b : ℕ} (h : Adjacent β γ m b) (d : Arrangement β (m+1) r)
    (x : Branch r) (hx : x.count = m)

namespace Adjacent

theorem common {i : ℕ} (hi : i ≤ b) :
    (h.merge d).expandTo x i = d.expandTo x i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Arrangement.expandTo,h.merge_before d hi,h.before (by omega),ih (by omega),Arrangement.expandTo]

include h hx in
theorem count_to (i : ℕ) (hi : i ≤ m) :
    (d.expandTo x i).count = β i + (m-i) := by
  induction i with
  | zero =>
    rw [Arrangement.expandTo,h.zero,Nat.zero_add,Nat.sub_zero,hx]
  | succ j ih =>
    have prev := ih (by omega)
    rw [Arrangement.expandTo,Branch.count_join (by omega) (h.lower d j (by omega))]
    have := h.sum d j (by omega)
    omega

include h hx in
theorem before_pair (hb : b < m) (i : ℕ) (hi : i ≤ b) :
    d.expandTo (x.joinAt b (fork r)) i =
      (d.expandTo x i).joinAt (β i + (b-i)) (fork r) := by
  induction i with
  | zero =>
    rw [Arrangement.expandTo,Arrangement.expandTo,h.zero,Nat.zero_add,Nat.sub_zero]
  | succ j ih =>
    rw [Arrangement.expandTo,Arrangement.expandTo,ih (by omega)]
    have w := h.count_to d x hx j (by omega)
    have f : (fork r).count = 2 := rfl
    have c := h.sum d j (by omega)
    exact Branch.disjoint (by omega) (by omega) (by omega) (h.lower d j (by omega)) (by omega)

include hx in
theorem at_pair (hb : b < m) :
    (h.merge d).expandTo x (b+1) = d.expandTo (x.joinAt b (fork r)) (b+2) := by
  have c := h.count_to d x hx b hb.le
  have w := h.sum d b (by omega)
  rw [Arrangement.expandTo,h.common d x le_rfl,h.merge_pair d hb,h.before le_rfl,
    Branch.binary_join (by omega) (h.lower d b (by omega)) (h.lower d (b+1) (by omega)),w,
    Arrangement.expandTo,Arrangement.expandTo,h.before_pair d x hx hb b le_rfl,
    Nat.sub_self,Nat.add_zero (β b)]

include hx in
theorem after_pair (i : ℕ) (lo : b < i) (hi : i ≤ m) :
    (h.merge d).expandTo x i = d.expandTo (x.joinAt b (fork r)) (i+1) := by
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases e : b = j
    · subst j; exact h.at_pair d x hx (by omega)
    have hj : b < j := by omega
    rw [Arrangement.expandTo,h.merge_after d hj,h.after hj (by omega),ih hj (by omega),← Arrangement.expandTo]

include hx in
theorem total_pair (hb : b < m) :
    (h.merge d).total x = d.total (x.joinAt b (fork r)) := by
  rw [Arrangement.total,Arrangement.total,h.after_pair d x hx m hb le_rfl,h.merge_after d hb]

include h hx in
theorem outer_prefix (i : ℕ) (hi : i ≤ m) :
    d.expandTo ((fork r).joinAt 0 x) i = (fork r).joinAt 0 (d.expandTo x i) := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Arrangement.expandTo,Arrangement.expandTo,ih (by omega)]
    have c := h.count_to d x hx j (by omega)
    have f : (fork r).count = 2 := rfl
    exact (Branch.nested (x:=fork r) (y:=d.expandTo x j) (a:=0) (b:=β j)
      (by omega) (by omega) (h.lower d j (by omega)) |>.trans (by rw [Nat.zero_add])).symm

include hx in
theorem total_last (hm : 1 ≤ m) (hb : b = m) :
    (h.merge d).total x = d.total ((fork r).joinAt 0 x) := by
  subst b
  have c := h.count_to d x hx m le_rfl
  rw [Nat.sub_self,Nat.add_zero (β m)] at c
  have lower : 1 ≤ (d.expandTo x m).count := by
    have := h.increasing (m-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  rw [Arrangement.total,Arrangement.total,h.common d x le_rfl,h.merge_final d rfl,
    Branch.final_join lower (h.lower d m (by omega)) (h.lower d (m+1) (by omega)),c,
    Arrangement.expandTo,h.outer_prefix d x hx m le_rfl]

end Adjacent

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
