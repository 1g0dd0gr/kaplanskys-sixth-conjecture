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

public import LeanK6.LinkInvariants.LinkGeometry.Oriented
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

abbrev Pattern (D : Type) := D → E3 → E3 → Prop

def line (d : D) (p q : E3) : Pattern D := fun c x v =>
  d = c ∧ (∃ s ∈ Ico (0:ℝ) 1, blend p q s = x) ∧ ∃ r : ℝ, 0 < r ∧ r • v = q-p

def drawing (a b : V → E3) (d : V → D) : Pattern D :=
  fun c x v => ∃ i, line (d i) (a i) (b i) c x v

def Clear (a b : V → E3) : Prop :=
  ∀ ⦃i j⦄ ⦃s t⦄, s ∈ Ico (0:ℝ) 1 → t ∈ Ico (0:ℝ) 1 →
    blend (a i) (b i) s = blend (a j) (b j) t → i = j ∧ s = t

theorem blend_step (p q : E3) (s t : ℝ) :
    blend p q (s+t) = blend p q s + t • (q-p) := by unfold blend;module

theorem blend_eq (p q : E3) (s : ℝ) : blend p q s = p + s • (q-p) := by
  simpa only [zero_add,blend_zero] using blend_step p q 0 s

theorem Clear.inj {x y : V → E3} (h : Clear x y) : Injective x :=
  fun _ _ e => (h (left_mem_Ico.mpr zero_lt_one) (left_mem_Ico.mpr zero_lt_one)
    (by simpa only [blend_zero] using e)).1

theorem Clear.distinct {x y : V → E3} (h : Clear x y) (i : V) : x i ≠ y i := by
  intro e
  have m := h (i:=i) (j:=i) (s:=0) (t:=1/2) (by constructor <;>norm_num)
    (by constructor <;>norm_num) (by rw [e,blend_self,blend_self])
  norm_num at m

theorem Clear.corner {x : V → E3} (h : Clear x (x ∘ σ)) (i : V) :
    0 ∉ segment ℝ (x i - x (σ.symm i)) (x (σ i) - x i) := by
  rw [segment_eq_image]
  rintro ⟨t,ht,e⟩
  change blend _ _ t = 0 at e
  have u : 0 < t := ht.1.lt_of_ne fun z => by
    rw [← z,blend_zero] at e
    exact h.distinct (σ.symm i) (by simpa [comp] using (sub_eq_zero.mp e).symm)
  have r : t < 1 := ht.2.lt_of_ne fun z => by
    rw [z,blend_one] at e
    exact h.distinct i (sub_eq_zero.mp e).symm
  have g := h (i:=σ.symm i) (j:=i) (s:=t) (t:=t) ⟨u.le,r⟩ ⟨u.le,r⟩ (by
    rw [comp_apply,Equiv.apply_symm_apply,comp_apply]
    have v : blend (x i) (x (σ i)) t - blend (x (σ.symm i)) (x i) t =
        blend (x i - x (σ.symm i)) (x (σ i) - x i) t := by unfold blend;module
    exact (sub_eq_zero.mp (v.trans e)).symm)
  exact h.distinct (σ.symm i) (by rw [comp_apply,Equiv.apply_symm_apply,g.1])

theorem Clear.probe {x : V → E3} (h : Clear x (x ∘ σ)) (i : V) :
    ∃ P : Probe, P (x (σ.symm i)) < P (x i) ∧ P (x i) < P (x (σ i)) := by
  let v := x i - x (σ.symm i)
  let w := x (σ i) - x i
  have k : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have d : Disjoint ({(0:E3)} : Set E3) (segment ℝ v w) :=
    disjoint_singleton_left.mpr (h.corner i)
  obtain ⟨P,a,b,f,m,g⟩ := geometric_hahn_banach_closed_compact
    (convex_singleton _) isClosed_singleton (convex_segment v w) k d
  have p : 0 < a := by simpa using f 0 rfl
  refine ⟨P,sub_pos.mp ?_,sub_pos.mp ?_⟩
  · rw [← map_sub]
    exact p.trans (m.trans (g _ (left_mem_segment ..)))
  rw [← map_sub]
  exact p.trans (m.trans (g _ (right_mem_segment ..)))

end LeanK6.Divisibility.Strands
end

