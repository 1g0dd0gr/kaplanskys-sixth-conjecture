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
public import LeanK6.SphereIntegrality.WeightProfiles.Distances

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

def Thin (S : Profile D ρ N) (f : S.Values ℝ) (p : X) : Prop :=
  let _ := D.top
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j →
    |f y i - f y j| ≤ C * ‖Chart.back D p y‖ * S.gap y i j

structure BranchJet (S : Profile D ρ N) (f : S.Values ℝ) (d : S.Values (Covec D.E)) (p : X) :
    Prop where
  deriv : ∀ i, Deriv D (S.mean p i f) (d p i) p
  thin : S.Thin f p

section
omit [IsUltrametricDist K]
theorem Thin.constant (S : Profile D ρ N) (f : S.Values ℝ) (p : X) :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j → f y i = f y j) →
      S.Thin f p := by
  let _ := D.top
  dsimp only
  intro k
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [k] with y h i j e
  simp [h i j e]

theorem Thin.smaller (b : S.Thin f p) :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j →
      |g y i - g y j| ≤ |f y i - f y j|) → S.Thin g p := by
  let _ := D.top
  dsimp only
  intro k
  obtain ⟨C,c,h⟩ := b
  refine ⟨C,c,?_⟩
  filter_upwards [h,k] with y r s i j e using (s _ _ e).trans (r _ _ e)

theorem Thin.add (a : S.Thin f p) (b : S.Thin g p) : S.Thin (f+g) p := by
  let _ := D.top
  obtain ⟨A,k,u⟩ := a
  obtain ⟨B,l,v⟩ := b
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [u,v] with y h t i j r
  simp only [Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ r) (t _ _ r)).trans_eq (by ring))

theorem Thin.neg (a : S.Thin f p) : S.Thin (-f) p := by
  let _ := D.top
  refine a.smaller (.of_forall fun x i j _ => ?_)
  simp only [Pi.neg_apply,← neg_sub',abs_neg,le_refl]

theorem BranchJet.congr (h : S.BranchJet f d p) :
    let _ := D.top
    (∀ᶠ y in 𝓝 p, f y = g y) → d p = e p → S.BranchJet g e p := by
  let _ := D.top
  dsimp only
  intro r l
  constructor
  · intro i
    rw [← l]
    apply (h.deriv i).congr
    filter_upwards [r] with y hy
    rw [mean,mean,hy]
  refine h.thin.smaller ?_
  filter_upwards [r] with y hy i j _
  rw [hy]

theorem BranchJet.add (a : S.BranchJet f d p) (b : S.BranchJet g e p) :
    S.BranchJet (f+g) (d+e) p := by
  refine ⟨fun i => ?_,a.thin.add b.thin⟩
  have eq : S.mean p i (f+g) = fun y => S.mean p i f y + S.mean p i g y :=
    funext fun y => map_add (avg (S.mult y) (S.bag p i y)) (f y) (g y)
  rw [eq]
  exact (a.deriv i).add (b.deriv i)

theorem BranchJet.neg (a : S.BranchJet f d p) : S.BranchJet (-f) (-d) p := by
  refine ⟨fun i => ?_,a.thin.neg⟩
  have eq : S.mean p i (-f) = fun y => - S.mean p i f y :=
    funext fun y => map_neg (avg (S.mult y) (S.bag p i y)) (f y)
  rw [eq]
  exact HasStrictFDerivAt.neg (a.deriv i)

theorem BranchJet.sub (a : S.BranchJet f d p) (b : S.BranchJet g e p) :
    S.BranchJet (f-g) (d-e) p := by rw [sub_eq_add_neg,sub_eq_add_neg]; exact a.add b.neg

end

variable [FiniteDimensional K W]

theorem Thin.mean_diff (b : S.Thin f p) {ε : ℝ} (he : 0 < ε) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i, |S.mean p (S.branch p y i) f y - f y i| ≤ ε * ‖Chart.back D p y‖ := by
  let _ := D.top
  obtain ⟨C,c,h⟩ := b
  filter_upwards [h,S.narrow p (show 0 < ε/(C+1) by positivity)] with y hy u i
  apply S.mean_dev
  intro k t
  have e : C*S.gap y k i ≤ ε := by
    have q := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp (u _ _ t)
    linarith [show 0 ≤ S.gap y k i from norm_nonneg _]
  exact (hy _ _ t).trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem BranchJet.cont (b : S.BranchJet f d p) {ε : ℝ} (he : 0 < ε) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i, |f y i - f p (S.branch p y i)| < ε := by
  let _ := D.top
  have a (i : S.ι p) : ∀ᶠ y in 𝓝 p, |S.mean p i f y - f p i| < ε/2 := by
    have l := (b.deriv i).cont.tendsto
    rw [S.mean_self] at l
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp l _ (half_pos he)
  filter_upwards [eventually_all.mpr a,b.thin.mean_diff one_pos,
    (Chart.tendsto_back D p).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact half_pos he))]
    with y hy k l i
  have t := k i
  rw [one_mul,abs_sub_comm] at t
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (t.trans_lt l) (hy _)).trans_eq (add_halves ε))

end Profile

end Tilt
end SphereIntegrality
end
