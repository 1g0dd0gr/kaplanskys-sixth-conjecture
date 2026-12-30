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
public import LeanK6.LinkInvariants.ClosedBraids.Sections
public import LeanK6.LinkInvariants.Braiding.Word

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open DiskBraids LeanK6.PeriodMaps.Atlas LeanK6.Divisibility.Braiding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def shift (a : Letter m) : Letter (m + 1) :=
  ⟨⟨a.edge.i + 1, Nat.succ_lt_succ a.edge.bound⟩, a.over⟩

theorem symbol_shift (a : Letter m) : (shift a).symbol = DiskBraids.up m a.symbol := by
  simp only [Letter.symbol, shift]
  split <;> simp [up_gen]

theorem product_shift (w : List (Letter m)) :
    product (w.map shift) = DiskBraids.up m (product w) := by
  induction w with
  | nil => simp [product]
  | cons a w ih => rw [List.map_cons, product, ih, symbol_shift, product, map_mul]

variable {C : Type} {p r : List C}

def letters : ∀ {p r : List C}, Script p r → (m : ℕ) → p.length = m → List (Letter m)
  | _, _, .wires _, _, _ => []
  | _, _, .positive _ _ _, _, h => [⟨⟨0, by simp at h; omega⟩, true⟩]
  | _, _, .negative _ _ _, _, h => [⟨⟨0, by simp at h; omega⟩, false⟩]
  | _, _, .push _ _, 0, h => nomatch h
  | _, _, .push _ u, m + 1, h => (letters u m (Nat.succ.inj h)).map shift
  | _, _, .cat u v, m, h => letters u m h ++ letters v m (u.length_eq.symm.trans h)

theorem product_letters (u : Script p r) (m : ℕ) (h : p.length = m) :
    product (letters u m h) = u.word m h := by
  induction u generalizing m with
  | wires => rfl
  | positive | negative => simp [letters, product, Letter.symbol, Script.word]
  | push i u ih =>
    subst m
    erw [letters, product_shift, ih _ rfl, Script.word]
  | cat u v ih ik => rw [letters, product_append, ih, ik, Script.word]

abbrev code (u : Script p r) := letters u p.length rfl

theorem scan_word (u : Script p r) :
    Sheet.read _ (PathClasses.loop (projectLoop (scan (code u)))) = u.word _ rfl :=
  (read_scan _).trans (product_letters u _ rfl)

theorem code_colored (u : Script p p) : endsAt (code u) ∈ young p.get := by
  have h : u.word _ rfl ∈ colored p := u.braid.property
  rw [colors] at h
  rw [endsAt, code, product_letters]
  exact h

def painted (p : List C) {g : Perm p.length} (b : Travel g) (h : g ∈ young p.get) :
    Path (base p) (base p) :=
  (b.map (action (young p.get)).cont).cast rfl
    ((action (young p.get)).move_eq ⟨g, h⟩ _).symm

theorem erase_painted (p : List C) {g : Perm p.length} (b : Travel g) (h : g ∈ young p.get) :
    erase (young p.get) (origin p.length) (PathClasses.loop (painted p b h)) =
      PathClasses.loop (projectLoop b) := rfl

theorem scan_colored (u : Script p p) :
    artin p (PathClasses.loop (painted p (scan (code u)) (code_colored u))) = u.braid := by
  apply Subtype.ext
  rw [artin_erase, erase_painted, scan_word]
  rfl

def paint (u : Script p p) : Component (endsAt (code u)) → C :=
  color p.get (code_colored u)

@[simp] theorem paint_slot (u : Script p p) (i : Fin p.length) :
    paint u (component _ i) = p.get i := rfl

end LeanK6.Divisibility.SpatialBraid
end

