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
public import LeanK6.SphereIntegrality.WeightProfiles.Correction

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
variable {δ ε P : ℝ}
namespace BranchCover
variable (A : S.BranchCover δ)
variable (H : ℝ →ₗ[ℚ] ℝ) {j k : A.base.J}

def anchor (x : X) : A.base.J := (A.cover.active (Set.mem_univ x)).choose

theorem mem (x : X) : A.anchor x ∈ A.base.live x := (A.cover.active (Set.mem_univ x)).choose_spec.1

def Resonant (P : ℝ) : Prop :=
  0 < P ∧ ∀ x, ∀ j ∈ A.base.live x, ∀ k ∈ A.base.live x, ∀ i, Cong P (A.c j k x i + H (A.c j k x i)) 0

variable {A H}

theorem Resonant.compatible (r : A.Resonant H P) (h : j ∈ A.base.live x) (e : k ∈ A.base.live x)
    (i : S.ι x) : Cong P (A.adjusted H j x i) (A.adjusted H k x i) := by
  obtain ⟨n,q⟩ := r.2 _ _ h _ e i
  exact ⟨n,by rw [A.adjusted_sub];rwa [sub_zero] at q⟩

def solution [FiniteDimensional K W] (r : A.Resonant H P) : S.Periodic P where
  pos := r.1
  t x := A.adjusted H (A.anchor x) x
  d x := A.slope H (A.anchor x) x
  act := by
    intro a x i
    rw [A.adjusted_move]
    exact r.compatible ((A.base.right_mem a x _).mp (A.mem _)) (A.mem x) i
  reps := by
    let _ := D.top
    dsimp only
    intro p
    obtain ⟨j,k⟩ := A.cover p (Set.mem_univ p)
    refine ⟨A.adjusted H j,?_⟩
    filter_upwards [k] with y e
    have t : j ∈ A.base.live y := by_contra fun h => one_ne_zero (e.symm.trans (A.base.off h).1)
    exact ⟨r.compatible t (A.mem y),(A.adjusted_jet H t).congr (.of_forall fun _ => rfl)
      (A.slope_eq H j (A.anchor y) y)⟩

theorem df_bound {C : Finset ℝ} {s : ℝ} (f : A.Conforms x C s)
    (k : ∀ u ∈ C, |H u| ≤ ε) (h : j ∈ A.base.live x) (i : S.ι x) :
    ‖A.df H j x i‖ ≤ ε * A.base.grad_sum A.cover x := by
  rw [Bumps.grad_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l e
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (k _ (f _ h _ e i).1) (norm_nonneg _)

theorem df_pair {C : Finset ℝ} {s : ℝ} (f : A.Conforms x C s) (h : j ∈ A.base.live x)
    {i l : S.ι x} (a : S.gap x i l < s) : A.df H j x i = A.df H j x l :=
  sum_congr rfl fun k e => by rw [(f _ h _ e i).2 l a]

theorem initial [FiniteDimensional K W] (A : S.BranchCover δ) (k : 0 < δ) : S.Initial δ := by
  have := S.plain
  obtain ⟨C,s,a,f⟩ := A.finite
  obtain ⟨B,b,y⟩ := A.base.grad_bound A.cover
  let r := min δ (δ/32*s)
  have u : 0 < r := by unfold r; positivity
  obtain ⟨P,L,p,e⟩ := RationalPeriods.approximate C (div_pos u b)
  let H := L - LinearMap.id
  have z : A.Resonant H P := by
    refine ⟨p,fun x j hj l hl i => ?_⟩
    simpa [H] using (e _ (f x _ hj _ hl i).1).1
  have m (x : X) (i : S.ι x) : ‖A.df H (A.anchor x) x i‖ ≤ r := by
    have t : ∀ c ∈ C, |H c| ≤ r/B := fun c l => (e c l).2
    exact (df_bound (f x) t (A.mem x) i).trans
      ((mul_le_mul_of_nonneg_left (y x) (by positivity : 0 ≤ r/B)).trans_eq
        (div_mul_cancel₀ _ b.ne'))
  refine ⟨P,solution z,?_,?_⟩
  · intro x i
    change ‖(bend δ (S.α x i) + A.df H (A.anchor x) x i) - _‖ ≤ _
    rw [add_sub_cancel_left]
    exact (m _ _).trans (min_le_left _ _)
  intro x i l
  change ‖((bend δ (S.α x i) + A.df H (A.anchor x) x i) -
    (bend δ (S.α x l) + A.df H (A.anchor x) x l)) - _‖ ≤ _
  rw [add_sub_add_comm,bend_diff,add_sub_cancel_left]
  rcases lt_or_ge (S.gap x i l) s with v|v
  · rw [df_pair (H := H) (f x) (A.mem x) v,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  have d : r ≤ δ/32*s := min_le_right _ _
  nlinarith only [m x i,m x l,d,mul_le_mul_of_nonneg_left v k.le]

end BranchCover

theorem weights_of_primitives [FiniteDimensional K W] [CharZero K]
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → S.Primitives δ) : HasWeights S := by
  apply weights_of_initial
  intro δ a k
  obtain ⟨A⟩ := cover_of_primitives (h δ a k)
  exact A.initial a

end Profile

end Tilt
end SphereIntegrality
end
