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

public import LeanK6.SphereIntegrality.HarmonicMaps.Iterate
public import LeanK6.SphereIntegrality.HarmonicMaps.Balance

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The energy of the fixed point -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net

attribute [local instance] InnerProductSpace.complexToReal

section Net
variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {H H' : X → X → ℝ}

theorem Inv.add (h : Inv N H) (h' : Inv N H') : Inv N fun x y => H x y+H' x y :=
  ⟨fun i => (h.cont i).add (h'.cont i), fun g x y => by rw [h.inv, h'.inv]⟩

theorem Inv.sub (h : Inv N H) (h' : Inv N H') : Inv N fun x y => H x y-H' x y :=
  ⟨fun i => (h.cont i).sub (h'.cont i), fun g x y => by rw [h.inv, h'.inv]⟩

theorem Inv.swap (h : Inv N H) : Inv N fun x y => H y x :=
  ⟨fun i => (h.cont i).comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩, fun g x y => h.inv g y x⟩

theorem inv_dist {Y : Type} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {U V : X → Y} (hU : Cts N U) (hV : Cts N V)
    (eU : ∀ (g : Γ) x, U (g • x) = g • U x) (eV : ∀ (g : Γ) x, V (g • x) = g • V x) : Inv N fun x y => dist (U x) (V y)^2 := by
  refine ⟨fun i => ?_, fun g x y => by rw [eU, eV, dist_smul]⟩
  have a := hU i 1
  have b := hV i 1
  simp only [one_smul] at a b
  exact (continuous_dist.comp_continuousOn ((a.comp continuousOn_fst fun p hp => (mem_prod.mp hp).1).prodMk
    (b.comp continuousOn_snd fun p hp => (mem_prod.mp hp).2))).pow 2

theorem inv_left {Y : Type} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {U V : X → Y} (hU : Cts N U) (hV : Cts N V)
    (eU : ∀ (g : Γ) x, U (g • x) = g • U x) (eV : ∀ (g : Γ) x, V (g • x) = g • V x) : Inv N fun x _ => dist (U x) (V x)^2 := by
  refine ⟨fun i => ?_, fun g x y => by rw [eU, eV, dist_smul]⟩
  have a := hU i 1
  have b := hV i 1
  simp only [one_smul] at a b
  exact (continuous_dist.comp_continuousOn ((a.comp continuousOn_fst fun p hp => (mem_prod.mp hp).1).prodMk
    (b.comp continuousOn_fst fun p hp => (mem_prod.mp hp).1))).pow 2

theorem J_pos [MeasurableSpace W] [BorelSpace W] (K : Ker N) (C : N.Current) (hH : Inv N H) (h0 : ∀ x y, 0 ≤ H x y) : 0 ≤ K.J C H := by
  by_cases hi : Nonempty N.ι
  · have := K.J_ge C hH h0 hi.some MeasurableSet.empty (empty_subset _) le_rfl (by simp)
    simpa using this
  · rw [not_nonempty_iff] at hi
    simp [Ker.J]
end Net

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]
  {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {h ε : ℝ} {u₀ U : X → Y}

/-- The energy of the fixed point is at most the energy of the initial map. -/
theorem Sol.energy (S : Sol s h ε u₀ U) (hu : Cts s.net u₀) (e₀ : ∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) (ε1 : ε < 1) :
    (heat s h).J (cur s) (fun x y => dist (U x) (U y)^2) ≤ (heat s h).J (cur s) fun x y => dist (u₀ x) (u₀ y)^2 := by
  obtain ⟨⟨pos, hU, ε0, _, hV⟩, eU, -⟩ := S
  let H (x y : X) : ℝ := dist (u₀ x) (U y)^2-dist (U x) (U y)^2-dist (U x) (u₀ x)^2
  have i₁ := inv_dist hu hU e₀ eU
  have i₂ := inv_dist hU hU eU eU
  have i₃ := inv_dist hu hu e₀ e₀
  have i₄ := inv_left hU hu eU e₀
  have iH : Inv s.net H := (i₁.sub i₂).sub i₄
  have cts (y : Y) : Cts s.net fun x => dist y (U x)^2 := hU.comp _ (by fun_prop : Continuous fun z : Y => dist y z^2)
  have h₁ : 0 ≤ (heat s h).J (cur s) H := (heat s h).J_nonneg (cur s) iH fun x => by
    have v := (hV x).var (u₀ x)
    have m := pos x
    simp only [Avg.mix, avg, dist_self] at v
    set P := (heat s h).op (cur s) (fun y => dist (U x) (U y)^2) x with hP
    set Q := (heat s h).op (cur s) (fun y => dist (u₀ x) (U y)^2) x with hQ
    have e : (heat s h).op (cur s) (H x) x = Q-P-dist (U x) (u₀ x)^2*mass s h x := by
      have e₁ : H x = fun y => dist (u₀ x) (U y)^2+((-1)*dist (U x) (U y)^2+(-dist (U x) (u₀ x)^2)*1) := funext fun y => by simp only [H]; ring
      have c₁ : Cts s.net fun _ : X => (-dist (U x) (u₀ x)^2)*1 := Cts.const _ _
      have c₂ : Cts s.net fun y => (-1)*dist (U x) (U y)^2 := (cts (U x)).comp (N := s.net) (k := fun t => (-1)*t) (by fun_prop)
      have c₃ : Cts s.net fun y => (-1)*dist (U x) (U y)^2+(-dist (U x) (u₀ x)^2)*1 := fun i g => (c₂ i g).add (c₁ i g)
      rw [e₁, (heat s h).op_add (cur s) (cts _) c₃, (heat s h).op_add (cur s) c₂ c₁, (heat s h).op_mul, (heat s h).op_mul, ← hP, ← hQ, mass]
      ring
    rw [e]
    have a0 := sq_nonneg (dist (U x) (u₀ x))
    set a := dist (U x) (u₀ x)^2
    have v' : (1+ε)*a+(1-ε)*((mass s h x)⁻¹*P) ≤ (1-ε)*((mass s h x)⁻¹*Q) := by linarith
    have v'' := mul_le_mul_of_nonneg_left v' m.le
    have k (T : ℝ) : mass s h x*((1-ε)*((mass s h x)⁻¹*T)) = (1-ε)*T := by field_simp
    rw [mul_add, k, k] at v''
    have : (1-ε)*(P+a*mass s h x) ≤ (1-ε)*Q := by nlinarith [mul_nonneg (mul_nonneg ε0 a0) m.le]
    linarith [le_of_mul_le_mul_left this (by linarith)]
  have h₂ : 0 ≤ (heat s h).J (cur s) fun x y => H y x := by rwa [(heat s h).J_symm (cur s) iH iH.swap]
  have iD := i₃.sub i₂
  have iR := iD.sub (iH.add iH.swap)
  have h₃ : 0 ≤ (heat s h).J (cur s) fun x y => (dist (u₀ x) (u₀ y)^2-dist (U x) (U y)^2)-(H x y+H y x) := J_pos _ _ iR fun x y => by
    have := Avg.quad (u₀ x) (u₀ y) (U y) (U x)
    rw [dist_comm (u₀ y) (U y), dist_comm (U y) (U x)] at this
    simp only [H]
    rw [dist_comm (U y) (U x)]
    linarith
  have e₁ : (fun x y => dist (u₀ x) (u₀ y)^2) = fun x y => dist (U x) (U y)^2+((H x y+H y x)+((dist (u₀ x) (u₀ y)^2-dist (U x) (U y)^2)-(H x y+H y x))) :=
    funext fun x => funext fun y => by ring
  have j₁ := (iH.add iH.swap).add iR
  have j₂ := i₂.add j₁
  rw [e₁, (heat s h).J_add (cur s) i₂ j₁ j₂, (heat s h).J_add (cur s) (iH.add iH.swap) iR j₁, (heat s h).J_add (cur s) iH iH.swap (iH.add iH.swap)]
  linarith
end HarmonicMaps
