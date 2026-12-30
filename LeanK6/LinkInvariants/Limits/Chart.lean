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

public import LeanK6.LinkInvariants.Limits.Plane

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


def Checks (L : Test) (a b : ℝ) (f : ℝ → E3) (v : E3) : Prop :=
  v ≠ 0 ∧ L v v = 0 ∧ StrictMonoOn ((L v) ∘ f) (Ioo a b)

def Chart (L : Test) (l : Filter I) (F : I → ℝ → E3) (x : ℝ) (v : E3) : Prop :=
  ∃ a b, x ∈ Ioo a b ∧ ∀ᶠ p in l ×ˢ 𝓝 v, Checks L a b (F p.1) p.2

variable {L : Test} {F G : I → ℝ → E3} {P : Probe} {v : E3}

theorem Chart.pull (h : Chart L l F x v) {q : J → I} (t : Tendsto q k l) :
    Chart L k (F ∘ q) x v := by
  obtain ⟨a,b,d,e⟩ := h
  have m : Tendsto (fun p : J × E3 => (q p.1,p.2)) (k ×ˢ 𝓝 v) (l ×ˢ 𝓝 v) :=
    (t.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨a,b,d,m.eventually e⟩

theorem test_blend (P : Probe) (v w : E3) (r : ℝ) :
    P (blend v w r) = (1-r)*P v + r*P w := by simp [blend]

theorem positive_blend {v w : E3} (p : 0 < P v) (q : 0 < P w) (e : r ∈ Icc (0 : ℝ) 1) :
    0 < P (blend v w r) := by
  rw [test_blend]
  rcases e.1.eq_or_lt with h|h
  · rw [← h]; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr e.2) p.le) (mul_pos h q)

theorem test_increases {v v' w w' : E3}
    (p : P v < P v') (q : P w < P w') (e : r ∈ Icc (0 : ℝ) 1) :
    P (blend v w r) < P (blend v' w' r) := by
  rw [test_blend,test_blend]
  rcases e.1.eq_or_lt with h|h
  · rw [← h]; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left p.le (sub_nonneg.mpr e.2))
    (mul_lt_mul_of_pos_left q h)

theorem Chart.blend (h : Chart L l F x v) (g : Chart L l G x v) {R : I → ℝ}
    (p : ∀ᶠ i in l, R i ∈ Icc (0 : ℝ) 1) :
    Chart L l (fun i t => LinkApprox.blend (F i t) (G i t) (R i)) x v := by
  obtain ⟨a,b,e,m⟩ := h
  obtain ⟨c,d,f,n⟩ := g
  refine ⟨max a c,min b d,⟨max_lt e.1 f.1,lt_min e.2 f.2⟩,?_⟩
  filter_upwards [m,n,tendsto_fst.eventually p] with y u w r
  refine ⟨u.1,u.2.1,?_⟩
  intro s hs t ht l
  exact test_increases
    (u.2.2 (Ioo_subset_Ioo (le_max_left ..) (min_le_left ..) hs)
      (Ioo_subset_Ioo (le_max_left ..) (min_le_left ..) ht) l)
    (w.2.2 (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..) hs)
      (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..) ht) l) r

theorem Chart.injective (h : Chart L l F x v) {U : J → I} (g : Tendsto U k l)
    {S T : J → ℝ} (p : Tendsto S k (𝓝 x)) (q : Tendsto T k (𝓝 x)) :
    ∀ᶠ j in k, F (U j) (S j) = F (U j) (T j) → S j = T j := by
  obtain ⟨a,b,e,m⟩ := h
  have d := isOpen_Ioo.eventually_mem e
  filter_upwards [(g.prodMk (tendsto_const_nhds (x:=v))).eventually m,p.eventually d,q.eventually d]
    with i z u w r
  exact z.2.2.injOn u w (congrArg (L v) r)

end LeanK6.Divisibility.LinkLimit
end

