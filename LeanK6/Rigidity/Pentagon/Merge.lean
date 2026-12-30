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

public import LeanK6.Rigidity.Pentagon.Binary
public import LeanK6.Rigidity.Pentagon.Arrangement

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

open Slots

structure Adjacent (β γ : ℕ → ℕ) (m b : ℕ) : Prop where
  bound : b ≤ m
  zero : β 0 = 0
  increasing : ∀ i, i ≤ m+1 → β i < β (i+1)
  skip : ∀ i, i ≤ m+1 → γ i = β (Cable.skip (b+1) i)

variable {β γ : ℕ → ℕ} {b : ℕ} (h : Adjacent β γ m b) (d : Arrangement β (m+1) r)

namespace Adjacent

include h in
theorem before {i : ℕ} (hi : i ≤ b) : γ i = β i := by
  have := h.bound
  rw [h.skip _ (by omega),Cable.skip,ite_eq_left (by omega)]

include h in
theorem after {i : ℕ} (hb : b < i) (hi : i ≤ m+1) : γ i = β (i+1) := by
  rw [h.skip _ hi,Cable.skip,ite_eq_right (by omega)]

include h in
theorem lower (i : ℕ) (hi : i ≤ m+1) : 1 ≤ (d.branch i).count := by
  have := h.increasing i hi
  rw [d.sizes i hi,size]
  omega

include h in
theorem sum (i : ℕ) (hi : i ≤ m+1) : β i + (d.branch i).count = β (i+1) := by
  rw [d.sizes i hi,size,Nat.add_sub_of_le (h.increasing i hi).le]

def merge : Arrangement γ m r where
  branch i := if i < b then d.branch i else if i = b then
      if b < m then Branch.binary (d.branch b) (d.branch (b+1))
      else Branch.finalPair (d.branch b) (d.branch (b+1))
    else d.branch (i+1)
  sizes i hi := by
    have hb := h.bound
    dsimp only [size]
    by_cases u : i < b
    · rw [ite_eq_left u,d.sizes _ (by omega),h.before u.le,h.before u]
      rfl
    rw [ite_eq_right u]
    by_cases v : i = b
    · subst i
      have l := h.lower d b (by omega)
      have n := h.lower d (b+1) (by omega)
      have g := h.sum d b (by omega)
      have c := h.sum d (b+1) (by omega)
      rw [ite_eq_left rfl,h.before le_rfl,h.after (by omega) (by omega)]
      split
      · rw [Branch.count_binary l n]; omega
      · rw [Branch.count_final l n]; omega
    rw [ite_eq_right v,d.sizes _ (by omega),h.after (show b < i by omega) (by omega),
      h.after (show b < i+1 by omega) (by omega)]
    rfl
  ordered i hi := by
    have hb := h.bound
    split
    · exact d.ordered _ (by omega)
    split
    · split
      · exact (d.ordered _ (by omega)).binary (d.ordered _ (by omega))
      · exact (d.ordered _ (by omega)).finalPair (d.ordered _ (by omega))
    · exact d.ordered _ (by omega)

theorem merge_before {i : ℕ} (hi : i < b) : ((h.merge d).branch i) = d.branch i := by
  simp only [merge,ite_eq_left hi]

theorem merge_pair (hb : b < m) :
    (h.merge d).branch b = Branch.binary (d.branch b) (d.branch (b+1)) := by
  simp [merge,hb]

theorem merge_final (hb : b = m) :
    (h.merge d).branch b = Branch.finalPair (d.branch b) (d.branch (b+1)) := by
  simp [merge,hb]

theorem merge_after {i : ℕ} (hi : b < i) : (h.merge d).branch i = d.branch (i+1) := by
  simp only [merge,ite_eq_right (not_lt_of_ge hi.le),ite_eq_right hi.ne']

end Adjacent

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
