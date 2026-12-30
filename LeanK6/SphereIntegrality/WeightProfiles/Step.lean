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
public import LeanK6.SphereIntegrality.WeightProfiles.Error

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable {S : Profile D ρ N} {p x : X}
variable {f g : S.Values ℝ} {d e : S.Values (Covec D.E)}
variable {P : ℝ}
namespace Periodic
variable (T : S.Periodic P) {σ : ℝ} {u : Cut D}
variable [FiniteDimensional K W] {T : S.Periodic P}
    {δ η τ r c b : ℝ} (h : T.Step σ r τ u)
include h

theorem step_shift (tr : 0 ≤ τ) (q : τ ≤ 1) (k : 0 ≤ r) (x : X) (i : S.ι x) :
    ‖T.shift σ x i • u.grad x‖ ≤ r := by
  by_cases e : u.grad x = 0
  · simpa [e]
  have p := norm_pos_iff.mpr e
  rw [norm_smul,← le_div_iff₀ p]
  apply avg.norm_le (S.positive x) (pool_ne h.pos i)
  intro j a
  rw [le_div_iff₀ p,Real.norm_eq_abs]
  have l := mem_pool.mp a
  exact (h.slow x j i l).trans ((mul_le_mul_of_nonneg_left (h.smallD x e j i l) tr).trans
    (mul_le_of_le_one_left k q))

theorem step_adjust (f : T.Control δ b η) (k : 0 ≤ δ) (l : δ ≤ 1) (a : η ≤ 1)
    (tr : 0 ≤ τ) (q : τ ≤ 1) (p : 0 ≤ r) (x : X) (i : S.ι x) :
    ‖T.adjust σ u x i‖ ≤ 5*r := by
  unfold adjust
  apply (norm_add_le _ _).trans
  rw [show 5*r = 4*r+r by ring]
  refine add_le_add ?_ (step_shift h tr q p x i)
  by_cases e : u.val x = 0
  · simp only [e,zero_smul,norm_zero]; positivity
  rw [norm_smul,Real.norm_of_nonneg (u.nonneg x)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (u.le _)).trans
  rw [← avg.sub_const (S.positive _) (pool_ne h.pos i)]
  exact avg.norm_le (S.positive _) (pool_ne h.pos i) fun j m =>
    ((f.pair x j i).bound k l a).trans
      (mul_le_mul_of_nonneg_left (h.scale x e j i (mem_pool.mp m)) (by norm_num))

theorem jets_sub (a : T.Zone σ x) {i j : S.ι x} (e : S.gap x i j < σ) :
    T.jets σ u x i - T.jets σ u x j = (1-u.val x) • (T.d x i - T.d x j) -
      central P (T.t x i - T.t x j) • u.grad x := by
  simp only [jets,Pi.add_apply,adjust,a.equal i j e]
  rw [add_sub_add_comm,add_sub_add_comm,← sub_smul (T.shift σ x i) (T.shift σ x j) (u.grad x),T.shift_sub h.pos a e,neg_smul]
  simp only [smul_sub,sub_smul,one_smul]
  abel

theorem step_pair (f : T.Control δ b η) (z : 0 ≤ η) (tr : 0 ≤ τ)
    (w : 10*r ≤ τ*σ) (e : ∀ x i, ‖T.adjust σ u x i‖ ≤ 5*r) (x : X) (i j : S.ι x) :
    ClosePair δ (η+τ) (S.α x i - S.α x j) (T.jets σ u x i - T.jets σ u x j) := by
  let _ := D.top
  have k := f.pair x i j
  by_cases m : S.gap x i j < σ
  · rcases h.good x with g|g
    · simpa only [jets,adjust,Pi.add_apply,g.self_of_nhds,u.off g,zero_smul,smul_zero,add_zero] using
        k.weak (le_add_of_nonneg_right tr)
    rw [jets_sub h g.self_of_nhds m]
    apply k.reduced z (sub_nonneg.mpr (u.le _)) (sub_le_self _ (u.nonneg _))
    rw [norm_smul,Real.norm_eq_abs]
    exact h.slow x i j m
  simp only [jets,Pi.add_apply,add_sub_add_comm]
  apply k.moved
  refine (norm_sub_le _ _).trans ((add_le_add (e x i) (e x j)).trans ?_)
  rw [show 5*r+5*r = 10*r by ring]
  exact w.trans (mul_le_mul_of_nonneg_left (le_of_not_gt m) tr)

theorem step_control [CharZero K] (f : T.Control δ b η) (k : 0 ≤ δ) (l : δ ≤ 1)
    (z : 0 ≤ η) (a : η ≤ 1) (tr : 0 ≤ τ) (q : τ ≤ 1) (p : 0 ≤ r)
    (w : 10*r ≤ τ*σ) (v : 5*r ≤ c) :
    (flatten h.toReady).Control δ (b+c) (η+τ) := by
  have e := step_adjust h f k l a tr q p
  refine ⟨fun x i => ?_,step_pair h f z tr w e⟩
  change ‖_ - (T.d x i + T.adjust σ u x i)‖ ≤ _
  rw [← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add (f.single x i) ((e x i).trans v))

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
