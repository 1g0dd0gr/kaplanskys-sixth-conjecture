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
public import LeanK6.SphereIntegrality.NormDeformations.Twist
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {n : ℕ} {P c d u v x y : ℝ}

theorem Cong.ico (h : 0 < P) (c x : ℝ) : Cong P (toIcoMod h c x) x :=
  ⟨-toIcoDiv h c x, by rw [toIcoMod_sub_self,zsmul_eq_mul]⟩

theorem Cong.ico_unique (e : Cong P x y) (hx : x ∈ Set.Ico c (c+P))
    (hy : y ∈ Set.Ico c (c+P)) : x = y :=
  e.eq_of_short (abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)

def margin (n : ℕ) (P : ℝ) := P / (4*(n+1:ℝ))

theorem margin_pos (n : ℕ) (h : 0 < P) : 0 < margin n P := by unfold margin; positivity

theorem margin_eq (n : ℕ) (P : ℝ) : (4*((n:ℝ)+1))*margin n P = P := by
  unfold margin
  field_simp

theorem margin_le (n : ℕ) (h : 0 < P) : margin n P ≤ P/4 := by
  nlinarith [margin_eq n P,margin_pos n h,Nat.cast_nonneg (α := ℝ) n]

theorem gap_exists (h : 0 < P) (r : Fin n → ℝ) :
    ∃ c : ℝ, ∀ i d, Cong P d (r i) → margin n P ≤ |d-c| := by
  let δ := margin n P
  let y (j : Fin (n+1)) : ℝ := (4*(j.val:ℝ)+2)*δ
  have d0 : 0 < δ := margin_pos n h
  have lb (j : Fin (n+1)) : δ ≤ y j := by
    unfold y
    nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  have ub (j : Fin (n+1)) : y j+δ ≤ P := by
    have t : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have eq : 4*((n:ℝ)+1)*δ = P := margin_eq n P
    unfold y
    nlinarith
  have sep {j k : Fin (n+1)} (lt : j < k) : y j + 2*δ < y k := by
    have t : (j.val:ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt lt
    unfold y
    nlinarith
  by_contra! no
  choose f d co s using fun j => no (y j)
  have m (j : Fin (n+1)) : d j ∈ Set.Ico 0 (0+P) := by
    obtain ⟨a,b⟩ := abs_lt.mp (s j)
    change -δ < _ at a
    change _ < δ at b
    exact ⟨by linarith [lb j],by linarith [ub j]⟩
  have inj : Function.Injective f := by
    intro i j e
    have a := co i
    rw [e] at a
    have same := (a.trans (co j).symm).ico_unique (m i) (m j)
    have s' (j) : -δ < d j-y j ∧ d j-y j < δ := abs_lt.mp (s j)
    rcases lt_trichotomy i j with ij|eq|ji
    · linarith [sep ij,(s' i).2,(s' j).1]
    · exact eq
    · linarith [sep ji,(s' j).2,(s' i).1]
  simpa using Fintype.card_le_of_injective f inj

def unwind (h : 0 < P) (r : Fin n → ℝ) (x : ℝ) := toIcoMod h (gap_exists h r).choose x

theorem unwind_cong (h : 0 < P) (r : Fin n → ℝ) (x : ℝ) :
    Cong P (unwind h r x) x := Cong.ico h _ _

theorem unwind_short (h : 0 < P) (r : Fin n → ℝ) (i : Fin n)
    (co : Cong P d (y-r i)) (s : |d| < margin n P) :
    unwind h r y - unwind h r (r i) = d := by
  let c := (gap_exists h r).choose
  let x := unwind h r (r i)
  have hx : Cong P x (r i) := unwind_cong h r _
  have hi : x ∈ Set.Ico c (c+P) := toIcoMod_mem_Ico h _ _
  have low := (gap_exists h r).choose_spec i x hx
  have high := (gap_exists h r).choose_spec i (x-P) (by
    apply Cong.trans _ hx
    exact ⟨-1,by push_cast; ring⟩)
  change margin n P ≤ |x-c| at low
  change margin n P ≤ |x-P-c| at high
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)] at low
  rw [abs_of_nonpos (by linarith [hi.2])] at high
  have m : d+x ∈ Set.Ico c (c+P) :=
    ⟨by linarith [(abs_lt.mp s).1],by linarith [(abs_lt.mp s).2]⟩
  have q := co.add hx
  rw [sub_add_cancel] at q
  apply sub_eq_iff_eq_add.mpr
  exact ((unwind_cong h r y).trans q.symm).ico_unique (toIcoMod_mem_Ico h c y) m

end Tilt
end SphereIntegrality
end
