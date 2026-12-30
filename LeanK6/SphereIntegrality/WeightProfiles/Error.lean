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
public import LeanK6.SphereIntegrality.WeightProfiles.Flatten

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
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {δ η τ r : ℝ} {a w b : Covec E}

theorem bend_diff (δ : ℝ) (a b : Covec E) : bend δ a - bend δ b = bend δ (a-b) := by
  rw [bend,bend,bend,ContinuousLinearMap.sub_comp,smul_sub,sub_sub_sub_comm]

theorem bend_dist (k : 0 ≤ δ) (a : Covec E) : ‖a - bend δ a‖ ≤ δ * ‖a‖ := by
  rw [bend,sub_sub_cancel,norm_smul,Real.norm_of_nonneg k]
  apply mul_le_mul_of_nonneg_left _ k
  apply (a.opNorm_comp_le _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [J,norm_smul,Complex.norm_I,one_mul]
  exact ContinuousLinearMap.norm_id_le

def ClosePair (δ η : ℝ) (a w : Covec E) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ‖w - c • bend δ a‖ ≤ (η+c*δ/16)*‖a‖

namespace ClosePair
theorem start (q : ‖w - bend δ a‖ ≤ (δ/16)*‖a‖) : ClosePair δ 0 a w :=
  ⟨1,zero_le_one,le_rfl,by simpa only [one_smul,one_mul,zero_add]⟩

theorem weak (h : ClosePair δ η a w) (q : η ≤ τ) : ClosePair δ τ a w := by
  obtain ⟨c,l,p,k⟩ := h
  exact ⟨c,l,p,k.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))⟩

theorem bound (h : ClosePair δ η a w) (k : 0 ≤ δ) (l : δ ≤ 1) (z : η ≤ 1) :
    ‖w‖ ≤ 4 * ‖a‖ := by
  obtain ⟨c,p,q,g⟩ := h
  have a' := bend_dist k a
  rw [norm_sub_rev] at a'
  have s : ‖bend δ a‖ ≤ 2*‖a‖ := by
    linarith only [a',norm_le_norm_sub_add (bend δ a) a,mul_le_of_le_one_left (norm_nonneg a) l]
  have b : ‖c • bend δ a‖ ≤ 2*‖a‖ := by
    rw [norm_smul,Real.norm_of_nonneg p]
    exact (mul_le_of_le_one_left (norm_nonneg _) q).trans s
  have m : η + c * δ / 16 ≤ 2 := by linarith [mul_le_of_le_one_right p l]
  exact (norm_le_norm_sub_add w (c • bend δ a)).trans
    (by linarith only [b,g,mul_le_mul_of_nonneg_right m (norm_nonneg a)])

theorem moved (h : ClosePair δ η a w) (q : ‖b‖ ≤ τ*‖a‖) :
    ClosePair δ (η+τ) a (w+b) := by
  obtain ⟨c,l,p,k⟩ := h
  refine ⟨c,l,p,?_⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add k q).trans_eq (by ring))

theorem reduced (h : ClosePair δ η a w) (z : 0 ≤ η) (k : 0 ≤ r) (l : r ≤ 1)
    (q : ‖b‖ ≤ τ*‖a‖) : ClosePair δ (η+τ) a (r • w - b) := by
  obtain ⟨c,y,p,g⟩ := h
  refine ⟨r*c,mul_nonneg k y,(mul_le_of_le_one_left y l).trans p,?_⟩
  rw [mul_smul,sub_right_comm,← smul_sub r w (c • bend δ a)]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg k]
  refine (add_le_add (mul_le_mul_of_nonneg_left g k) q).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_left z l) (norm_nonneg a)]

end ClosePair
end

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
variable {δ η τ r c : ℝ}

structure Control (δ r η : ℝ) : Prop where
  single : ∀ x i, ‖S.α x i - T.d x i‖ ≤ r
  pair : ∀ x i j, ClosePair δ η (S.α x i - S.α x j) (T.d x i - T.d x j)

def Small (S : Profile D ρ N) (σ r : ℝ) (x : X) :=
  ∀ i j, S.gap x i j < σ → S.gap x i j ≤ r

def Slow (σ τ : ℝ) (x : X) (v : Covec D.E) :=
  ∀ i j, S.gap x i j < σ →
    |central P (T.t x i - T.t x j)| * ‖v‖ ≤ τ * S.gap x i j

structure Step (σ r τ : ℝ) (u : Cut D) : Prop extends T.Ready σ u where
  scale : ∀ x, u.val x ≠ 0 → Small S σ r x
  smallD : ∀ x, u.grad x ≠ 0 → Small S σ r x
  slow : ∀ x, T.Slow σ τ x (u.grad x)

variable {T : S.Periodic P}
theorem Slow.pull {v : Covec D.E} {w : Covec D.E} (g : Γ)
    (s : T.Slow σ τ (g • x) v) (e : ‖w‖ = ‖v‖) : T.Slow σ τ x w := by
  intro i j a
  rw [e]
  simpa only [S.gap_perm,T.central_perm] using s (S.perm g x i) (S.perm g x j) (by rwa [S.gap_perm])

theorem Small.pull (g : Γ) (s : Small S σ r (g • x)) : Small S σ r x := by
  intro i j a
  simpa only [S.gap_perm] using s (S.perm g x i) (S.perm g x j) (by rwa [S.gap_perm])

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
