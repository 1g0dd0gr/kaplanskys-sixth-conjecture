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
public import LeanK6.SphereIntegrality.LocalDecompositions.BasisPieces

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped Classical
open Finset Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev FormSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

structure FormFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  U : Set E
  op : IsOpen U
  ι : E → Type
  [fin : ∀ x, Fintype (ι x)]
  [inh : ∀ x, Nonempty (ι x)]
  ξ : ∀ x, ι x → FormSpace E
  m : ∀ x, ι x → ℕ
  pos : ∀ x i, 0 < m x i
  rank : ℕ
  total : ∀ x, ∑ i, m x i = rank
  classOf : ∀ x y, ι y → ι x
  inj : ∀ x ∈ U, Function.Injective (ξ x)
  self : ∀ x, classOf x x = id
  near : ∀ x ∈ U, ∀ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ i, ‖ξ y i - ξ x (classOf x y i)‖ < ε
  group : ∀ x ∈ U, ∀ᶠ y in 𝓝 x,
    ∀ i, m x i = ∑ j ∈ Finset.univ.filter (fun j => classOf x y j = i), m y j

attribute [instance] FormFamily.fin FormFamily.inh

namespace FormFamily
variable (A : FormFamily E) {x y p : E}

abbrev Values (V : Type) := ∀ x, A.ι x → V

def trace (f : A.Values ℂ) (x : E) : ℂ := ∑ i, (A.m x i : ℂ) * f x i

def eval (v : E) : A.Values ℂ := fun x i => A.ξ x i v

def monomial {k : ℕ} (v : Fin k → E) : A.Values ℂ := fun x i => ∏ j, A.ξ x i (v j)

def ExactAt (x : E) : Prop :=
  ∀ i, ∃ f : E → ℂ, HasFDerivAt f (A.ξ x i) x ∧
    ∀ᶠ y in 𝓝 x, ∃ j, HasFDerivAt f (A.ξ y j) y

structure Holomorphic : Prop where
  powers : ∀ (k : ℕ) (v : Fin k → E), DifferentiableOn ℂ (A.trace (A.monomial v)) A.U
  reg : ∀ x ∈ A.U, ∃ᶠ y in 𝓝 x, A.ExactAt y

theorem rank_pos (x : E) : 0 < A.rank := by
  rw [← A.total x]
  exact sum_pos (fun i _ => A.pos x i) Finset.univ_nonempty

theorem card_le (x : E) : Fintype.card (A.ι x) ≤ A.rank := by
  rw [← A.total x]
  simpa using sum_le_sum (s := Finset.univ) (fun i _ => (show 1 ≤ A.m x i from A.pos _ _))

theorem group_sum (h : x ∈ A.U) :
    ∀ᶠ y in 𝓝 x, ∀ a : A.ι x → ℂ,
      (∑ j, (A.m y j:ℂ) * a (A.classOf x y j)) = ∑ i, (A.m x i:ℂ) * a i := by
  filter_upwards [A.group x h] with y e a
  rw [← sum_fiberwise _ (A.classOf x y) (fun j => (A.m y j:ℂ) * a (A.classOf x y j))]
  refine sum_congr rfl fun i _ => ?_
  rw [e i,Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem cont_test {F : FormSpace E → ℂ} (h : x ∈ A.U) (c : Continuous F) :
    ContinuousAt (A.trace (fun y i => F (A.ξ y i))) x := by
  apply Metric.continuousAt_iff'.mpr
  intro ε p
  have r : 0 < (A.rank : ℝ) := by exact_mod_cast A.rank_pos x
  let t := ε/2/A.rank
  have u : 0 < t := by unfold t; positivity
  have k (i : A.ι x) : ∀ᶠ d in 𝓝 (0:ℝ), ∀ v : FormSpace E, ‖v-A.ξ x i‖ < d →
      ‖F v - F (A.ξ x i)‖ ≤ t := by
    obtain ⟨b,e,l⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := A.ξ x i)) _ u
    filter_upwards [gt_mem_nhds e] with d h v m
    rw [← dist_eq_norm] at m ⊢
    exact (l (m.trans h)).le
  have z : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,b,l⟩ := (z.and ((eventually_all.mpr k).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [A.near x h d b,A.group_sum h] with y n g
  rw [dist_eq_norm,trace,trace,← g (fun i => F (A.ξ x i)),← sum_sub_distrib]
  apply lt_of_le_of_lt ((norm_sum_le _ _).trans (sum_le_sum
    (g := fun i => (A.m y i:ℝ)*t) (fun i _ => ?_)))
  · rw [← sum_mul,← Nat.cast_sum,A.total]
    exact lt_of_eq_of_lt (show (A.rank:ℝ)*t=ε/2 by unfold t;field_simp) (half_lt_self p)
  rw [← mul_sub,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (l _ _ (n _)) (Nat.cast_nonneg _)

end FormFamily

end Tilt
end SphereIntegrality
end
