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
public import LeanK6.LinkInvariants.ClosedBraids.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.Braiding LeanK6.Divisibility.LinkApprox DiskBraids Function
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4500

variable {C : Type} {p : List C}

theorem front_letter (p : List C) (hp : p.length = m) (a : Letter m) :
    ∃ (q : List C) (u : Script p q), letters u m hp = [a] := by
  subst m
  induction p with
  | nil =>
    have h := a.edge.bound
    simp at h
  | cons i p ih =>
    rcases a with ⟨⟨k, hk⟩, over⟩
    cases k with
    | zero =>
      cases p with
      | nil => simp at hk
      | cons j p =>
        cases over
        · exact ⟨_, .negative j i p, rfl⟩
        · exact ⟨_, .positive i j p, rfl⟩
    | succ k =>
      have h' : k + 1 < p.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨q, v, hv⟩ := ih ⟨⟨k, h'⟩, over⟩
      refine ⟨_, .push i v, ?_⟩
      erw [letters, hv]
      rfl

theorem script_letters (p : List C) (hp : p.length = m) (w : List (Letter m)) :
    ∃ (q : List C) (u : Script p q), letters u m hp = w := by
  induction w generalizing p with
  | nil => exact ⟨_, .wires p, rfl⟩
  | cons a w ih =>
    obtain ⟨r, u, hu⟩ := front_letter p hp a
    obtain ⟨q, v, hv⟩ := ih r (u.length_eq.symm.trans hp)
    refine ⟨q, .cat u v, ?_⟩
    rw [letters, hu, hv]
    rfl

theorem script_of_colored_letters (p : List C) (w : List (Letter p.length))
    (hw : product w ∈ colored p) : ∃ u : Script p p, code u = w := by
  obtain ⟨q, u, hu⟩ := script_letters p rfl w
  have h : shuffle p.length (product w) p = p := hw
  rw [← hu, product_letters, u.labels] at h
  subst q
  exact ⟨u, hu⟩

def Letter.toggle (a : Letter m) : Letter m := ⟨a.edge, !a.over⟩

theorem Letter.toggle_symbol (a : Letter m) : a.toggle.symbol = a.symbol⁻¹ := by
  unfold toggle symbol
  cases h : a.over <;> simp

theorem product_inverse (w : List (Letter m)) :
    product (w.reverse.map Letter.toggle) = (product w)⁻¹ := by
  induction w with
  | nil => simp [product]
  | cons a w ih =>
    rw [List.reverse_cons, List.map_append, product_append, ih, List.map_singleton, product,
      product, Letter.toggle_symbol, one_mul, product, mul_inv_rev]

theorem product_surjective (m : ℕ) : Surjective (product (m := m)) := by
  intro g
  induction g using disk_induction with
  | one => exact ⟨[], rfl⟩
  | atom i =>
    by_cases h : i + 1 < m
    · exact ⟨[⟨⟨i, h⟩, true⟩], one_mul _⟩
    · rw [(relations m).small i (le_of_not_gt h)]
      exact ⟨[], rfl⟩
  | inv g ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨_, product_inverse w⟩
  | mul g h ih ik =>
    obtain ⟨v, rfl⟩ := ih
    obtain ⟨w, rfl⟩ := ik
    exact ⟨_, product_append w v⟩

theorem script_surjective (p : List C) : Surjective (fun u : Script p p => u.braid) := by
  intro β
  obtain ⟨w, hw⟩ := product_surjective p.length β.val
  have hn : product w ∈ colored p := hw.symm ▸ β.property
  obtain ⟨u, rfl⟩ := script_of_colored_letters p w hn
  exact ⟨u, Subtype.ext ((product_letters u _ rfl).symm.trans hw)⟩

theorem loop_surjective (p : List C) : Surjective (loopClass (p := p)) := by
  intro β
  obtain ⟨u, hu⟩ := script_surjective p (artin p β)
  exact ⟨u, (artin p).injective ((geometric_artin u).trans hu)⟩

theorem realize_letters (p : List C) (w : List (Letter p.length))
    (h : product w ∈ colored p) :
    ∃ (S : Stereo) (u : Script p p), code u = w ∧
      Realizes S u (Closure.close u.draw) ∧
      ∀ v : List (Letter p.length), Spells S (shadow (locus S u)) v ↔ v = w := by
  obtain ⟨S, hS⟩ := positive_chart
  obtain ⟨u, rfl⟩ := script_of_colored_letters p w h
  have hr := realizes_closed S hS u
  refine ⟨S, u, rfl, hr, ?_⟩
  intro v
  refine ⟨hr.recover, ?_⟩
  rintro rfl
  exact ⟨_, _, _, hr.sections.sections, hr.events, events_letters _⟩

theorem realize_colored (p : List C) (β : colored p) :
    ∃ (S : Stereo) (u : Script p p), Realizes S u (Closure.close u.draw) ∧
      artin p (loopClass u) = β := by
  obtain ⟨S, hS⟩ := positive_chart
  obtain ⟨u, rfl⟩ := script_surjective p β
  exact ⟨S, u, realizes_closed S hS u, geometric_artin u⟩

theorem realize_loop (p : List C) (β : LoopGroup p) :
    ∃ (S : Stereo) (u : Script p p), Realizes S u (Closure.close u.draw) ∧ loopClass u = β := by
  obtain ⟨S, hS⟩ := positive_chart
  obtain ⟨u, rfl⟩ := loop_surjective p β
  exact ⟨S, u, realizes_closed S hS u, rfl⟩

end LeanK6.Divisibility.SpatialBraid
end

