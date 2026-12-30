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

public import LeanK6.LinkInvariants.Limits.Sampling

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


structure Family [TopologicalSpace I] (F G : I → C → ℝ → E3) : Prop where
  core : ∀ i c, Periodic (F i c) 1
  vector : ∀ i c, Periodic (G i c) 1
  embeds : ∀ i, Embedded (F i)
  near : ∀ i, ∃ L, Approaches (𝓝 i) F G (F i) (G i) L

def Passage [Finite C] (f g f₀ g₀ : C → ℝ → E3) (col : C → D) (n : ℕ) [NeZero n] : Prop :=
  Admissible (sample n f g) ∧ ∀ d, Reads (sample n f g) col d →
    ∀ m : ℕ, Reads (sample (n * (m+1)) f₀ g₀) col d

variable [TopologicalSpace I] [Finite C] {F G : I → C → ℝ → E3}

theorem Family.passage (h : Family F G) (i : I) (col : C → D) :
    ∀ᶠ j in 𝓝 i, ∀ᶠ n : ℕ in atTop, Passage (F j) (G j) (F i) (G i) col (n+1) := by
  let X := (I × ℕ) × (ℕ × unitInterval)
  let l : Filter X := (𝓝 i ×ˢ atTop) ×ˢ ⊤
  let U : X → I := fun y => y.1.1
  let N : X → ℕ := fun y => y.1.2 + 1
  let M : X → ℕ := fun y => y.2.1 + 1
  let R : X → ℝ := fun y => y.2.2
  have u : Tendsto U l (𝓝 i) := tendsto_fst.comp tendsto_fst
  have a : Tendsto N l atTop := (tendsto_add_atTop_nat 1).comp (tendsto_snd.comp tendsto_fst)
  have b : Tendsto (fun y => N y * M y) l atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) a
  obtain ⟨L,e⟩ := h.near i
  have p := sample_tends (e.pull u) (fun _ => h.core _) (fun _ => h.vector _) a
  have q := sample_tends (e.pull (tendsto_const_nhds (f:=l) (x:=i)))
    (fun _ => h.core _) (fun _ => h.vector _) b
  have r := (p.subdivision M).join q (R:=R) (Eventually.of_forall fun y => y.2.2.property)
  have w := (p.eventually a (h.embeds i)).and (r.eventually b (h.embeds i))
  refine w.curry.curry.mono fun j z => z.mono fun n v => ?_
  have d := eventually_top.mp v
  have g : Admissible (sample (n+1) (F j) (G j)) := (d (0,0)).1
  refine ⟨g,fun x hx m => joinMesh_reads ?_ (divide_reads g hx (m+1))⟩
  exact fun t ht => (d (m,⟨t,ht⟩)).2

end LeanK6.Divisibility.LinkLimit
end

