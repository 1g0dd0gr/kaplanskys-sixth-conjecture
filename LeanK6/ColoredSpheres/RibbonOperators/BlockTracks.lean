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

public import LeanK6.ColoredSpheres.RibbonOperators.CrossWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 150000

/-! The positive exchange of two blocks as the explicit product of
the successive overpasses, independently of the colors. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open Module TensorProduct DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)

inductive BlockTrack (b : ℕ) : ℕ → (n : ℕ) → DiskBraids.Disk n → Prop where
  | nil : BlockTrack b 0 b 1
  | step {a n : ℕ} {g : DiskBraids.Disk n} (hg : BlockTrack b a n g) (h : b+1 ≤ n+1) :
    BlockTrack b (a+1) (n+1) (pad h (over (b+1) 0 b) * up n g)

theorem tracks_change (n : ℕ) {p q : List I} (h : p = q) :
    Tracks C T (1 : DiskBraids.Disk n) (changeOf C h) := by
  subst q
  exact track_refl C T n p

theorem block_tracks (p q : List I) {n : ℕ} (hn : (p++q).length = n) :
    ∃ g : DiskBraids.Disk n, BlockTrack q.length p.length n g ∧ Tracks C T g (crossOf C T p q) := by
  induction p generalizing n with
  | nil =>
    subst n
    refine ⟨1, .nil, ?_⟩
    rw [cross_nil]
    have h := (tracks_change C T q.length (List.append_nil q)).inv
    rw [inv_one] at h
    exact h
  | cons i p ih =>
    subst n
    obtain ⟨g,hg,hF⟩ := ih rfl
    have h : (i::q).length ≤ (p++q).length+1 := by
      rw [List.length_cons, List.length_append]
      omega
    have len : ((i::q)++p).length = (p++q).length+1 := by
      simp only [List.length_append,List.length_cons]
      omega
    refine ⟨_, .step hg h, ?_⟩
    rw [cross_cons]
    have he := ((tracks_pass C T i q).suffix p h rfl len).cat
      (tracks_change C T _ (List.append_assoc q [i] p))
    rw [one_mul] at he
    exact (hF.push i rfl).cat he

theorem cell_add {p q : List I} {x y : U p} {z w : U q}
    (hx : cell C p x = cell C q z) (hy : cell C p y = cell C q w) :
    cell C p (x+y) = cell C q (z+w) := by
  have h := cell_fst C hx
  subst q
  rw [cell_inj C hx, cell_inj C hy]

def attachCell (p : List I) (x : U p) (z : Bundle C) : Bundle C :=
  cell C (p++z.1) (joinOf C p z.1 (x ⊗ₜ[k] z.2))

theorem cell_change_eq {p q : List I} (h : p = q) (x : U p) :
    cell C p x = cell C q (changeOf C h x) := by
  subst q
  rfl

theorem attachCell_join (p q r : List I) (x : U p) (y : U q) (z : U r) :
    attachCell C p x (cell C (q++r) (joinOf C q r (y ⊗ₜ[k] z))) =
      cell C ((p++q)++r) (joinOf C (p++q) r (joinOf C p q (x ⊗ₜ[k] y) ⊗ₜ[k] z)) := by
  rw [cell_change_eq C (List.append_assoc p q r), join_assoc]
  rfl

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
