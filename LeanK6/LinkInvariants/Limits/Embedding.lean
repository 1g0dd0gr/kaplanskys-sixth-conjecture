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

public import LeanK6.LinkInvariants.Limits.Convergence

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


variable {F G : I → C → ℝ → E3} {f g : C → ℝ → E3} {L : C → ℝ → Test}

theorem Approaches.separate (h : Approaches l F G f g L) (e : Embedded f)
    (per : ∀ i c, Periodic (F i c) 1) (c d : C)
    {U : J → I} {S T : J → ℝ} (p : Tendsto U k l)
    (q : Tendsto S k (𝓝 s)) (v : Tendsto T k (𝓝 t)) :
    ∀ᶠ j in k, F (U j) c (S j) = F (U j) d (T j) → c = d ∧ ∃ b : ℤ, S j = T j + b := by
  by_cases r : f c s = f d t
  · obtain ⟨rfl,b,rfl⟩ := e c d s t r
    filter_upwards [(h.chart c (t+b)).injective p q (v.add_const (b : ℝ))] with i a w
    exact ⟨rfl,b,a (w.trans (periodic_add_int (per _ _) _ _).symm)⟩
  have z := ((h.pos c).along p q).prodMk_nhds ((h.pos d).along p v)
  have o : IsOpen {p : E3 × E3 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  filter_upwards [z.eventually (o.eventually_mem r)] with i w a
  exact (w a).elim

theorem Approaches.embedded [Finite C] (h : Approaches l F G f g L) (e : Embedded f)
    (per : ∀ i c, Periodic (F i c) 1) : ∀ᶠ i in l, Embedded (F i) := by
  refine eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
  let P (i : I) (q : ℝ × ℝ) := F i c q.1 = F i d q.2 → c = d ∧ ∃ b : ℤ, q.1 = q.2 + b
  have p : ∀ᶠ i in l, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P i q := by
    apply compact_uniform (isCompact_Icc.prod isCompact_Icc)
    intro q _
    exact h.separate e per c d tendsto_fst ((continuous_fst.tendsto q).comp tendsto_snd)
      ((continuous_snd.tendsto q).comp tendsto_snd)
  filter_upwards [p] with i v s t r
  have m (u : ℝ) : Int.fract u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨a,b,g⟩ := v (Int.fract s,Int.fract t) ⟨m _,m _⟩
    ((periodic_fract (per _ _) _).trans (r.trans (periodic_fract (per _ _) _).symm))
  exact ⟨a,lift_eq_of_fract g⟩

end LeanK6.Divisibility.LinkLimit
end

