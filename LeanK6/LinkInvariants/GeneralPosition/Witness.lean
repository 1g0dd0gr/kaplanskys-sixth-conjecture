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
public import LeanK6.LinkInvariants.GeneralPosition.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open scoped Classical

def probe (i : V) (j : V) : ℝ := if j = i then 1 else 0

theorem slope_add (x z y : V → ℝ) (i j : V) :
    slope (x + z) y i j = slope x y i j + slope z y i j := by
  simp only [slope, Pi.add_apply, div_eq_mul_inv]
  ring

theorem xAt_add (x z y : V → ℝ) (i j : V) (t : ℝ) :
    xAt (x + z) y i j t = xAt x y i j t + xAt z y i j t := by
  simp only [xAt, slope_add, Pi.add_apply]
  ring

namespace Pairing

variable {y : V → ℝ}

theorem delta_add (p : Pairing V) (x z y : V → ℝ) :
    p.delta (x + z) y = p.delta x y + p.delta z y := by
  simp only [delta, slope_add]
  ring

theorem gap_add (p : Pairing V) (x z y : V → ℝ) (t : ℝ) :
    p.gap (x + z) y t = p.gap x y t + p.gap z y t := by
  simp only [gap, xAt_add]
  ring

theorem mates_ab (p : Pairing V) : p.Mates p.a p.b := .inl (.inl ⟨rfl,rfl⟩)

theorem mates_ba (p : Pairing V) : p.Mates p.b p.a := .inl (.inr ⟨rfl,rfl⟩)

theorem mates_cd (p : Pairing V) : p.Mates p.c p.d := .inr (.inl ⟨rfl,rfl⟩)

theorem mates_dc (p : Pairing V) : p.Mates p.d p.c := .inr (.inr ⟨rfl,rfl⟩)

theorem same_of_mates (p q : Pairing V)
    (hab : q.Mates p.a p.b) (hcd : q.Mates p.c p.d) : p.Same q := by
  have dis (i j : V) (e₁ : EdgeEq p.a p.b i j) (e₂ : EdgeEq p.c p.d i j) : False := by
    rcases e₁ with ⟨ha,_⟩ | ⟨ha,_⟩ <;> rcases e₂ with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · exact p.ac (ha.trans hc.symm)
    · exact p.ad (ha.trans hd.symm)
    · exact p.ad (ha.trans hd.symm)
    · exact p.ac (ha.trans hc.symm)
  rcases hab with ab | cd <;> rcases hcd with ab' | cd'
  · exact (dis _ _ ab ab').elim
  · exact .inl ⟨ab,cd'⟩
  · exact .inr ⟨cd,ab'⟩
  · exact (dis _ _ cd cd').elim

theorem probe_gap (p : Pairing V) (hy : Function.Injective y)
    {i j : V} (h : p.Mates i j) :
    p.gap (probe i) y (y i) ≠ 0 ∧ p.gap (probe i) y (y j) = 0 := by
  have h₁ := hy.ne p.ab
  have h₂ := hy.ne p.cd
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · rw [gap, gap, xAt_first, xAt_second _ _ _ _ h₁]
    simp [probe, xAt, slope, p.ab.symm, p.ac.symm, p.ad.symm]
  · rw [gap, gap, xAt_first, xAt_second _ _ _ _ h₁]
    simp [probe, xAt, slope, p.ab, p.bc.symm, p.bd.symm]
  · rw [gap, gap, xAt_first, xAt_second _ _ _ _ h₂]
    simp [probe, xAt, slope, p.ac, p.bc, p.cd.symm]
  · rw [gap, gap, xAt_first, xAt_second _ _ _ _ h₂]
    simp [probe, xAt, slope, p.ad, p.bd, p.cd]

theorem probe_delta (p : Pairing V) (hy : Function.Injective y)
    {i j : V} (h : p.Mates i j) :
    p.delta (probe i) y ≠ 0 := by
  obtain ⟨hi,hj⟩ := p.probe_gap hy h
  intro he
  rw [gap_affine, he, zero_mul, add_zero] at hi hj
  exact hi hj

theorem probe_zero_iff (p : Pairing V) (hy : Function.Injective y)
    {i j : V} (h : p.Mates i j) (t : ℝ) :
    p.gap (probe i) y t = 0 ↔ t = y j := by
  have hd := p.probe_delta hy h
  have he := (p.probe_gap hy h).2
  refine ⟨fun hz => ?_,fun et => et.symm ▸ he⟩
  apply mul_left_cancel₀ hd
  rw [gap_affine] at hz he
  exact add_left_cancel (hz.trans he.symm)

theorem gap_witness (p : Pairing V) (hy : Function.Injective y) (t : ℝ) :
    ∃ x : V → ℝ, p.gap x y t ≠ 0 := by
  by_cases h : t = y p.b
  · refine ⟨probe p.b,?_⟩
    rw [h]
    exact (p.probe_gap hy p.mates_ba).1
  · exact ⟨probe p.a, fun e => h ((p.probe_zero_iff hy p.mates_ab t).mp e)⟩

theorem mate_exists (p : Pairing V) (i : V) (h : p.delta (probe i) y ≠ 0) :
    ∃ j : V, p.Mates i j := by
  by_cases ha : p.a = i
  · exact ⟨p.b,ha ▸ p.mates_ab⟩
  by_cases hb : p.b = i
  · exact ⟨p.a,hb ▸ p.mates_ba⟩
  by_cases hc : p.c = i
  · exact ⟨p.d,hc ▸ p.mates_cd⟩
  by_cases hd : p.d = i
  · exact ⟨p.c,hd ▸ p.mates_dc⟩
  exact (h (by simp [delta, slope, probe, ha, hb, hc, hd])).elim

def det (p q : Pairing V) (x y : V → ℝ) : ℝ :=
  p.gap x y 0 * q.delta x y - q.gap x y 0 * p.delta x y

theorem det_shift (p q : Pairing V) (x y : V → ℝ) (t : ℝ) :
    p.det q x y = p.gap x y t * q.delta x y - q.gap x y t * p.delta x y := by
  rw [gap_affine p _ _ t, gap_affine q _ _ t]
  unfold det
  ring

theorem mates_of_det (p q : Pairing V) (hy : Function.Injective y)
    (h : ∀ x : V → ℝ, p.det q x y = 0) {i j : V} (hij : p.Mates i j) : q.Mates i j := by
  have eq (x : V → ℝ) : p.gap x y (y j) * q.delta x y =
      q.gap x y (y j) * p.delta x y :=
    sub_eq_zero.mp ((p.det_shift q x y (y j)).symm.trans (h x))
  have hi := p.probe_delta hy hij
  have hz := (p.probe_gap hy hij).2
  have hu := eq (probe i)
  rw [hz, zero_mul] at hu
  have hv := (mul_eq_zero.mp hu.symm).resolve_right hi
  have hq : q.delta (probe i) y ≠ 0 := by
    intro hq
    obtain ⟨x,hx⟩ := q.gap_witness hy (y j)
    have e := eq (x + probe i)
    rw [gap_add, gap_add, delta_add, delta_add, hz, hv, hq, add_zero, add_zero, add_zero,
      eq x, mul_add] at e
    exact mul_ne_zero hx hi (left_eq_add.mp e)
  obtain ⟨l,hl⟩ := q.mate_exists i hq
  have hl' := hy ((q.probe_zero_iff hy hl (y j)).mp hv)
  exact hl'.symm ▸ hl

theorem det_witness (p q : Pairing V) (hy : Function.Injective y) (hne : ¬p.Same q) :
    ∃ x : V → ℝ, p.det q x y ≠ 0 := by
  by_contra! h
  exact hne (p.same_of_mates q (p.mates_of_det q hy h p.mates_ab)
    (p.mates_of_det q hy h p.mates_cd))

theorem det_eq_zero_of_level (p q : Pairing V) (x y : V → ℝ)
    (hp : p.delta x y ≠ 0) (hq : q.delta x y ≠ 0) (he : p.level x y = q.level x y) :
    p.det q x y = 0 := by
  have e := (div_eq_div_iff hp hq).mp he
  rw [neg_mul, neg_mul, neg_inj] at e
  exact sub_eq_zero.mpr e

end Pairing

end LeanK6.Divisibility.LinkPosition
end

