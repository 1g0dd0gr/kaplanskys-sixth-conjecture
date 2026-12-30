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
public import LeanK6.SphereIntegrality.IntegralModels.Chords

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

namespace Germ
variable {E : Estimate X M} {k : ℝ} {F : Germ E k} {γ : ℝ → X}
    {a b c L U : ℝ} {f g : ℝ → M}

open AffineMap
open scoped NNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Set V} {j : V → X} {P Q : ℝ → V} {C : ℝ} {D R : ℝ≥0}

theorem Along.reparam {a' b' : ℝ} {δ : ℝ → X} {φ : ℝ → ℝ}
    (h : F.Along γ a b L f) (cont : ContinuousOn φ (Icc a' b'))
    (mem : MapsTo φ (Icc a' b') (Icc a b)) (start : φ a' = a) (ab : a' ≤ b')
    (e : EqOn δ (γ ∘ φ) (Icc a' b')) : F.Along δ a' b' L (f ∘ φ) := by
  have ha : δ a' = γ a := by rw [e (left_mem_Icc.mpr ab),Function.comp_apply,start]
  refine ⟨by rw [Function.comp_apply,start,h.init],?_,?_⟩
  · intro t ht
    rw [ha,e ht]
    exact h.bd _ (mem ht)
  · intro t ht
    filter_upwards [((cont _ ht).tendsto_nhdsWithin mem).eventually (h.near _ (mem ht)),
      self_mem_nhdsWithin] with s h₁ h₂
    rw [ha,e ht,e h₂]
    exact h₁

theorem Along.congr {δ : ℝ → X} (h : F.Along γ 0 1 L f)
    (e : EqOn δ γ (Icc 0 1)) : F.Along δ 0 1 L f :=
  h.reparam (φ := id) continuousOn_id (mapsTo_id _) rfl zero_le_one e

def broken (P Q : ℝ → V) (t : ℝ) : V :=
  if t ≤ 1/2 then P (2*t) else Q (2*t-1)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem broken_left {t : ℝ} (h : t ≤ 1/2) : broken P Q t = P (2*t) :=
  ite_eq_left h

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem broken_right (e : P 1 = Q 0) {t : ℝ} (h : 1/2 ≤ t) :
    broken P Q t = Q (2*t-1) := by
  rcases h.eq_or_lt with rfl|lt
  · rw [broken_left le_rfl]; norm_num [e]
  · exact ite_eq_right lt.not_ge

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
@[simp] theorem broken_start (P Q : ℝ → V) : broken P Q 0 = P 0 := by
  simp [broken]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
@[simp] theorem broken_end (P Q : ℝ → V) : broken P Q 1 = Q 1 := by
  norm_num [broken]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem broken_mem (mp : MapsTo P (Icc 0 1) B) (mq : MapsTo Q (Icc 0 1) B) :
    MapsTo (broken P Q) (Icc 0 1) B := by
  intro t ht
  rw [broken]
  split
  · exact mp ⟨by linarith [ht.1],by linarith⟩
  · exact mq ⟨by linarith,by linarith [ht.2]⟩

omit [NormedSpace ℝ V] in
theorem broken_lipschitz (hp : LipschitzOnWith D P (Icc 0 1))
    (hq : LipschitzOnWith R Q (Icc 0 1)) (e : P 1 = Q 0) :
    LipschitzOnWith (2*(D+R)) (broken P Q) (Icc 0 1) := by
  have ap {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1/2) :
      dist (broken P Q s) (broken P Q t) ≤ 2*(↑D+↑R)*(t-s) := by
    rw [broken_left (st.trans ht),broken_left ht]
    have h := hp.dist_le_mul (2*s) ⟨by linarith,by linarith⟩ (2*t) ⟨by linarith,by linarith⟩
    rw [Real.dist_eq,abs_of_nonpos (by linarith)] at h
    nlinarith [R.coe_nonneg]
  have aq {s t : ℝ} (hs : 1/2 ≤ s) (st : s ≤ t) (ht : t ≤ 1) :
      dist (broken P Q s) (broken P Q t) ≤ 2*(↑D+↑R)*(t-s) := by
    rw [broken_right e hs,broken_right e (hs.trans st)]
    have h := hq.dist_le_mul (2*s-1) ⟨by linarith,by linarith⟩ (2*t-1) ⟨by linarith,by linarith⟩
    rw [Real.dist_eq,abs_of_nonpos (by linarith)] at h
    nlinarith [D.coe_nonneg]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  wlog st : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s]
    exact this t ht s hs (le_of_not_ge st)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st),neg_sub,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_add]
  rcases le_total t (1/2) with h|h
  · exact ap hs.1 st h
  rcases le_total (1/2) s with h'|h'
  · exact aq h' st ht.2
  exact (dist_triangle _ (broken P Q (1/2)) _).trans
    ((add_le_add (ap hs.1 h' le_rfl) (aq le_rfl h ht.2)).trans (by linarith))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Along.broken (hf : F.Along (j ∘ P) 0 1 L f) (hg : F.Along (j ∘ Q) 0 1 U g)
    (e : P 1 = Q 0) (hu : 0 ≤ U) :
    ∃ w, F.Along (j ∘ Germ.broken P Q) 0 1 (L+U) w ∧ w 1 = f 1 * g 1 := by
  have p : F.Along (j ∘ Germ.broken P Q) 0 (1/2) L (f ∘ fun t => 2*t) := by
    refine hf.reparam (by fun_prop) ?_ (by norm_num) (by norm_num) ?_
    · intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro t ht
      simp only [Function.comp_apply,broken_left ht.2]
  have q : F.Along (j ∘ Germ.broken P Q) (1/2) 1 U (g ∘ fun t => 2*t-1) := by
    refine hg.reparam (by fun_prop) ?_ (by norm_num) (by norm_num) ?_
    · intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro t ht
      simp only [Function.comp_apply,broken_right e ht.1]
  simpa only [Function.comp_apply, two_mul, add_halves, add_sub_cancel_right] using
    p.join q (by norm_num) (by norm_num) hu

end Germ
end SphereIntegrality
end
