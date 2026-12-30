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

public import LeanK6.LinkInvariants.SmoothApproximation.Vertices
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Framing (L : C1Link C E) where
  vector : C → ℝ → E
  periodic : ∀ i, Periodic (vector i) 1
  smooth : ∀ i, ContDiff ℝ 1 (vector i)
  transverse : ∀ i t, LinearIndependent ℝ ![deriv (L.curve i) t, vector i t]

def ribbon (f g : ℝ → E) (s a : ℝ) : E := f s + a • g s

def RibbonEmbedded (f g : C → ℝ → E) (r : ℝ) : Prop :=
  ∀ i j s t a b, |a| ≤ r → |b| ≤ r → ribbon (f i) (g i) s a = ribbon (f j) (g j) t b →
    i = j ∧ (∃ k : ℤ, s = t + k) ∧ a = b

theorem RibbonEmbedded.embedded {f g : C → ℝ → E} {r : ℝ}
    (h : RibbonEmbedded f g r) (hr : 0 ≤ r) : Embedded f := by
  intro i j s t he
  have h₀ : |(0 : ℝ)| ≤ r := by simpa only [abs_zero]
  have h' := h i j s t 0 0 h₀ h₀ (by simpa only [ribbon, zero_smul, add_zero] using he)
  exact ⟨h'.1, h'.2.1⟩

theorem RibbonEmbedded.vector_ne {f g : C → ℝ → E} {r : ℝ}
    (h : RibbonEmbedded f g r) (hr : 0 < r) (i : C) (s : ℝ) : g i s ≠ 0 := by
  intro he
  have h₀ : |(0 : ℝ)| ≤ r := by simpa only [abs_zero] using hr.le
  have h' := h i i s s 0 r h₀ (abs_of_pos hr).le (by simp [ribbon, he])
  exact hr.ne h'.2.2

theorem periodic_ribbon {f g : ℝ → E} (hf : Periodic f 1) (hg : Periodic g 1) (a : ℝ) :
    Periodic (fun t => ribbon f g t a) 1 := by
  intro t
  simp only [ribbon, hf t, hg t]

theorem ribbon_collision_slope {f g : ℝ → E} {s t a b : ℝ}
    (he : ribbon f g s a = ribbon f g t b) :
    ((a - b) / (t - s)) • g s = slope f s t + b • slope g s t := by
  have h₁ : (a - b) • g s = (f t - f s) + b • (g t - g s) := by
    unfold ribbon at he
    rw [sub_smul, smul_sub]
    rw [show a • g s = (f t + b • g t) - f s by rw [← he, add_sub_cancel_left]]
    abel
  rw [div_eq_inv_mul, mul_smul, h₁, smul_add, slope_def_module, slope_def_module, smul_comm b]

section Limits

variable {α : Type*} {l : Filter α} {n : α → ℕ} {s t u a b : α → ℝ}
  {f g : ℝ → E} {v w : α → ℤ → E} {x : ℝ}

theorem tendsto_of_le_mesh (hn : Tendsto n l atTop)
    (ha : ∀ i, |a i| ≤ 1 / (n i : ℝ)) : Tendsto a l (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_mesh hn)
  exact Eventually.of_forall fun i => (Real.norm_eq_abs _).trans_le (ha i)

theorem tendsto_ribbon_deformTo (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hn : Tendsto n l atTop) (hv : ∀ᶠ i in l, Nearby f (n i) (v i))
    (hw : ∀ᶠ i in l, Nearby g (n i) (w i)) (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s l (𝓝 x)) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ribbon (deformTo f (n i) (v i) (u i))
      (deformTo g (n i) (w i) (u i)) (s i) (a i)) l (𝓝 (f x)) := by
  simpa only [ribbon, zero_smul, add_zero] using
    (tendsto_deformTo hf hn hv hu hs).add (ha.smul (tendsto_deformTo hg hn hw hu hs))

theorem transverse_eventually {p q : α → E} {d z : E}
    (hi : LinearIndependent ℝ ![d, z]) (hp : Tendsto p l (𝓝 d)) (hq : Tendsto q l (𝓝 z)) :
    ∀ᶠ i in l, LinearIndependent ℝ ![p i, q i] := by
  have h : Tendsto (fun i => ![p i, q i]) l (𝓝 ![d, z]) := by
    rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · exact hp
    · exact hq
  exact h.eventually hi.eventually

theorem no_local_ribbon_collision [l.NeBot] (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hi : LinearIndependent ℝ ![deriv f x, g x]) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i)) (hw : ∀ᶠ i in l, Nearby g (n i) (w i))
    (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 x)) (hb : Tendsto b l (𝓝 0))
    (he : ∀ i, ribbon (deformTo f (n i) (v i) (u i)) (deformTo g (n i) (w i) (u i)) (s i) (a i)
      = ribbon (deformTo f (n i) (v i) (u i)) (deformTo g (n i) (w i) (u i)) (t i) (b i))
    (hne : ∀ i, ¬ (s i = t i ∧ a i = b i)) : False := by
  have hq := tendsto_deformTo hg.continuous.continuousAt hn hw hu hs
  have hst : ∀ᶠ i in l, s i ≠ t i := by
    filter_upwards [hq.eventually_ne (show g x ≠ 0 from hi.ne_zero 1)] with i hi' heq
    have he' := he i
    unfold ribbon at he'
    rw [← heq] at he'
    exact hne i ⟨heq, smul_left_injective ℝ hi' (add_left_cancel he')⟩
  have hd := (tendsto_deformTo_slope hf hn hv hu hs ht hst).add
    (hb.smul (tendsto_deformTo_slope hg hn hw hu hs ht hst))
  rw [zero_smul, add_zero] at hd
  obtain ⟨i, hi'⟩ := (transverse_eventually hi hd hq).exists
  exact (linearIndependent_fin2.mp hi').2 _ (ribbon_collision_slope (he i))

end Limits

end LeanK6.Divisibility.LinkApprox
