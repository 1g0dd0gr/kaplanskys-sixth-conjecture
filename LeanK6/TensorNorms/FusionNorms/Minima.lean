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
public import LeanK6.TensorNorms.FusionNorms.Words
public import LeanK6.TensorNorms.Filtrations.PairingGap

@[expose] public section
noncomputable section
namespace LeanK6.Statements.Fusion
open CategoryTheory CategoryTheory.Limits LeanK6.Orthogonal Module

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

section Trace

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W]
  {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ} {r : W → WithTop ℝ}
  {B : W → V → K} {c : WithTop ℝ}

def TraceMinimum (w : AddValuation K (WithTop ℝ)) (r : W → WithTop ℝ)
    (s : V → WithTop ℝ) (B : W → V → K) (c : WithTop ℝ) : Prop :=
  ∀ y, y ≠ 0 →
    ∃ z, IsLeast {z | ∃ x, x ≠ 0 ∧ z + s x = w (B y x)} z ∧ r y ≤ z ∧ z ≤ c + r y

theorem TraceMinimum.pullback {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {t : X → Y → K}
    (h : TraceMinimum w r s B c) (i : X ≃ₗ[K] W) (j : Y ≃ₗ[K] V)
    (he : ∀ x y, B (i x) (j y) = t x y) : TraceMinimum w (r ∘ i) (s ∘ j) t c := by
  intro x hx
  have hix : i x ≠ 0 := (map_ne_zero_iff i i.injective).mpr hx
  obtain ⟨z,⟨⟨y,hy,hy'⟩,hz⟩,lo,hi⟩ := h (i x) hix
  obtain ⟨y,rfl⟩ := j.surjective y
  refine ⟨z,⟨⟨y,(map_ne_zero_iff j j.injective).mp hy,?_⟩,?_⟩,lo,hi⟩
  · exact hy'.trans (congrArg w (he x y))
  rintro a ⟨y,hy,e⟩
  exact hz ⟨j y,(map_ne_zero_iff j j.injective).mpr hy,
    e.trans (congrArg w (he x y).symm)⟩

theorem TraceMinimum.detect (h : TraceMinimum w r s B c)
    (hr : IsNorm w r) (hs : IsNorm w s) (hc : c ≠ ⊤)
    (y : W) (hy : ∀ x, B y x = 0) : y = 0 := by
  by_contra hne
  obtain ⟨z,⟨⟨x,hx,e⟩,-⟩,-,hu⟩ := h y hne
  have hz : z ≠ ⊤ := ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨hc,mt (hr.top y).mp hne⟩) hu
  rw [hy,AddValuation.map_zero] at e
  exact WithTop.add_ne_top.mpr ⟨hz,mt (hs.top x).mp hx⟩ e

variable [FiniteDimensional K V] (hs : IsNorm w s)
    (balls : ScalarBalls w) (full : Function.Surjective w)
    (e : W ≃ₗ[K] Dual K V) (he : ∀ y x, e y x = B y x)
include hs balls full e he

theorem trace_dual_minimum (y : W) (hy : y ≠ 0) :
    IsLeast {z | ∃ x, x ≠ 0 ∧ z + s x = w (B y x)} (Orthogonal.dual w s (e y)) := by
  have : Nontrivial V := by
    by_contra hn
    apply hy
    apply e.injective
    apply LinearMap.ext
    intro x
    have hx : x = 0 := by
      by_contra h'
      exact hn ⟨x,0,h'⟩
    rw [hx,map_zero,map_zero]
  simp_rw [← he]
  exact hs.dual_inf balls full (e y)

theorem trace_minimum_of_gap (h : PairingGap w s r e c) : TraceMinimum w r s B c := by
  intro y hy
  exact ⟨_,trace_dual_minimum hs balls full e he y hy,h.lower y,h.upper y⟩

theorem gap_of_trace_minimum (hr : IsNorm w r) (h : TraceMinimum w r s B c) :
    PairingGap w s r e c := by
  suffices H : ∀ y, r y ≤ Orthogonal.dual w s (e y) ∧
      Orthogonal.dual w s (e y) ≤ c + r y from
    ⟨fun y => (H y).1,fun y => (H y).2⟩
  intro y
  by_cases hy : y = 0
  · rw [hy,map_zero,hr.zero,(hs.dual_norm balls full).zero]
    simp
  obtain ⟨z,hz,h₁,h₂⟩ := h y hy
  rw [(trace_dual_minimum hs balls full e he y hy).unique hz]
  exact ⟨h₁,h₂⟩
end Trace

section Sums

universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] {X : Type w}

structure SumMinimum (W : X → C) (r : ∀ u v, (W u ⟶ W v) → WithTop ℝ)
    {n : ℕ} (x : Fin n → X) (z : X) (e : ∀ i, W (x i) ⟶ W z) (q : ∀ i, W z ⟶ W (x i)) : Prop where
  source : ∀ y (f : W z ⟶ W y), r z y f = Finset.univ.inf fun i => r (x i) y (e i ≫ f)
  target : ∀ y (f : W y ⟶ W z), r y z f = Finset.univ.inf fun i => r y (x i) (f ≫ q i)

variable {K : Type*} [Field K] [Linear K C]
    {W : X → C} {r : ∀ u v, (W u ⟶ W v) → WithTop ℝ} {n : ℕ}
    {x : Fin n → X} {z : X} {e : ∀ i, W (x i) ⟶ W z} {q : ∀ i, W z ⟶ W (x i)}
    {val : AddValuation K (WithTop ℝ)}

theorem sum_minimum (norm : ∀ u v, IsNorm val (r u v))
    (comp : ∀ u v t (f : W u ⟶ W v) (g : W v ⟶ W t),
      r v t g + r u v f ≤ r u t (f ≫ g))
    (total : ∑ i, q i ≫ e i = 𝟙 _)
    (inc : ∀ i, 0 ≤ r (x i) z (e i)) (proj : ∀ i, 0 ≤ r z (x i) (q i)) :
    SumMinimum W r x z e q where
  source y f := by
    apply le_antisymm
    · exact Finset.le_inf fun i _ => (le_add_of_nonneg_right (inc i)).trans
        (comp (x i) z y _ f)
    have h : ∑ i, q i ≫ e i ≫ f = f := by
      simp only [← Category.assoc,← Preadditive.sum_comp,total,Category.id_comp]
    conv_rhs => rw [← h]
    refine (norm _ _).sum fun i hi => ?_
    exact (Finset.inf_le hi).trans ((le_add_of_nonneg_right (proj i)).trans
      (comp z (x i) y _ (e i ≫ f)))
  target y f := by
    apply le_antisymm
    · exact Finset.le_inf fun i _ => (le_add_of_nonneg_left (proj i)).trans
        (comp y z (x i) f _)
    have h : ∑ i, (f ≫ q i) ≫ e i = f := by
      simp only [Category.assoc,← Preadditive.comp_sum,total,Category.comp_id]
    conv_rhs => rw [← h]
    refine (norm _ _).sum fun i hi => ?_
    exact (Finset.inf_le hi).trans ((le_add_of_nonneg_left (inc i)).trans
      (comp y (x i) z (f ≫ q i) _))

omit [Linear K C] [Preadditive C] in
theorem SumMinimum.both {m : ℕ} {y : Fin m → X} {t : X}
    {a : ∀ i, W (y i) ⟶ W t} {b : ∀ i, W t ⟶ W (y i)}
    (s : SumMinimum W r x z e q) (l : SumMinimum W r y t a b) (f : W z ⟶ W t) :
    r z t f = Finset.univ.inf fun j => Finset.univ.inf fun i =>
      r (x i) (y j) (e i ≫ f ≫ b j) := by
  rw [l.target]
  simp_rw [s.source]

end Sums
end LeanK6.Statements.Fusion
end
