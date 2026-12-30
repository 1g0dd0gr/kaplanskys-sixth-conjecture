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

public import LeanK6.LinkInvariants.Limits.Common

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


variable [Finite C] {f g f₁ g₁ f₀ g₀ : C → ℝ → E3} {col : C → D} {d e : FramedLink D}

def Calculates (f g : C → ℝ → E3) (col : C → D) (d : FramedLink D) : Prop :=
  ∀ᶠ n : ℕ in atTop, Admissible (sample (n+1) f g) ∧ Reads (sample (n+1) f g) col d

theorem Calculates.unique (p : Calculates f g col d) (q : Calculates f g col e) : d = e := by
  obtain ⟨_,a,b⟩ := (Filter.Eventually.and p q).exists
  exact a.2.unique b.2 a.1.count

theorem same_sample {col : C → D} (p : Reads (sample n f g) col d) (q : Reads (sample m f g) col e)
    (h : 3 ≤ n) (r : n = m) : d = e := by
  subst m
  exact p.unique q h

omit [NeZero n] [NeZero m] in
theorem Passage.agree (p : Passage f g f₀ g₀ col (n+1))
    (q : Passage f₁ g₁ f₀ g₀ col (m+1)) (u : Reads (sample (n+1) f g) col d) :
    Reads (sample (m+1) f₁ g₁) col d := by
  obtain ⟨e,v⟩ := all_determined q.1 col
  have a := same_sample (p.2 d u m) (q.2 e v n)
    (lower_bound p.1.count (m+1)) (Nat.mul_comm ..)
  rwa [a]

variable [TopologicalSpace I] {F G : I → C → ℝ → E3}

theorem Family.nearby (h : Family F G) (i : I) (col : C → D) :
    ∃ d, ∀ᶠ j in 𝓝 i, Calculates (F j) (G j) col d := by
  have u := h.passage i col
  obtain ⟨n,p⟩ := u.self_of_nhds.exists
  obtain ⟨d,w⟩ := all_determined p.1 col
  refine ⟨d,u.mono fun j e => ?_⟩
  exact e.mono fun _ q => ⟨q.1,p.agree q w⟩

theorem Family.calculates (h : Family F G) (i : I) (col : C → D) :
    ∃ d, Calculates (F i) (G i) col d := by
  obtain ⟨d,p⟩ := h.nearby i col
  exact ⟨d,p.self_of_nhds⟩

theorem Family.locally (h : Family F G) (i : I) (col : C → D) :
    ∀ᶠ j in 𝓝 i, ∀ d, Calculates (F i) (G i) col d ↔ Calculates (F j) (G j) col d := by
  obtain ⟨d,p⟩ := h.nearby i col
  have u := p.self_of_nhds
  filter_upwards [p] with j q e
  exact ⟨fun v => (u.unique v) ▸ q,fun v => (q.unique v) ▸ u⟩

theorem Family.equivalent [PreconnectedSpace I] (h : Family F G) (i j : I) (col : C → D) :
    ∀ d, Calculates (F i) (G i) col d ↔ Calculates (F j) (G j) col d := by
  exact isPreconnected_univ.induction₂
    (fun i j => ∀ d, Calculates (F i) (G i) col d ↔ Calculates (F j) (G j) col d)
    (fun i _ => (h.locally i col).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ u v d => (u d).trans (v d))
    (fun _ _ _ _ u d => (u d).symm) (mem_univ i) (mem_univ j)

end LeanK6.Divisibility.LinkLimit
end

