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

public import LeanK6.LinkInvariants.Braiding.Letters
public import LeanK6.ColoredSpheres.RibbonOperators.Tracks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.ColoredSpheres.Braid DiskBraids
namespace Script
variable {p q : List C}

theorem length_eq (u : Script p q) : p.length = q.length := by
  induction u with
  | wires | positive | negative => rfl
  | push _ _ ih => exact congrArg Nat.succ ih
  | cat _ _ ih ik => exact ih.trans ik

def word : ∀ {p q : List C}, Script p q → (m : ℕ) → p.length = m → DiskBraids.Disk m
  | _, _, .wires _, _, _ => 1
  | _, _, .positive .., m, _ => gen m 0
  | _, _, .negative .., m, _ => (gen m 0)⁻¹
  | _, _, .push _ _, 0, h => nomatch h
  | _, _, .push _ u, m+1, h => DiskBraids.up m (u.word m (Nat.succ.inj h))
  | _, _, .cat u v, m, h => v.word m (u.length_eq.symm.trans h) * u.word m h

theorem shift_letters (m : ℕ) (g : DiskBraids.Disk m) (i : C) (p : List C) (hp : p.length = m) :
    shuffle (m+1) (DiskBraids.up m g) (i::p) = i :: shuffle m g p := by
  induction g using disk_induction generalizing p with
  | one => rw [map_one,map_one,map_one]; rfl
  | atom j =>
    rw [up_gen,shuffle_gen,shuffle_gen,switch_apply,ite_eq_left (by simp [hp]),
        switch_apply,ite_eq_left hp]
    rfl
  | mul g h ih ik =>
    rw [map_mul,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ik p hp,
        ih _ ((shuffle_length h p).trans hp)]
  | inv g ih =>
    rw [map_inv,map_inv]
    apply (shuffle (m+1) (DiskBraids.up m g)).injective
    rw [perm_apply_inverse,ih _ ((shuffle_length _ p).trans hp),map_inv,perm_apply_inverse]

theorem labels (u : Script p q) (m : ℕ) (hp : p.length = m) :
    shuffle m (u.word m hp) p = q := by
  induction u generalizing m with
  | wires => rw [word,map_one]; rfl
  | positive i j p => rw [word,shuffle_gen,switch_apply,ite_eq_left hp]; rfl
  | negative i j p =>
    rw [word,map_inv]
    apply (shuffle m (gen m 0)).injective
    rw [perm_apply_inverse,shuffle_gen,switch_apply,ite_eq_left (show (i::j::p).length = m from hp)]
    rfl
  | push i u ih =>
    subst m
    erw [word,shift_letters _ _ _ _ rfl,ih _ rfl]
  | cat u v ih ik =>
    rw [word,map_mul,Equiv.Perm.mul_apply,ih m hp,ik]

def braid (u : Script p p) : DiskBraids.colored p := ⟨u.word _ rfl,u.labels _ rfl⟩

end Script
end LeanK6.Divisibility.Braiding
end
