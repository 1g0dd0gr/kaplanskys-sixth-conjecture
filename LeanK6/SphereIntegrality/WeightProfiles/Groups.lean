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
public import LeanK6.SphereIntegrality.NormDeformations.HarmonicProfile
public import LeanK6.SphereIntegrality.NormDeformations.Average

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

abbrev Values (S : Profile D ρ N) (V : Type) := ∀ x, S.ι x → V

abbrev mult (S : Profile D ρ N) (x : X) := (S.parts x).mass

def bag (S : Profile D ρ N) (p : X) (i : S.ι p) (y : X) : Finset (S.ι y) :=
  univ.filter fun j => S.branch p y j = i

omit [IsUltrametricDist K] in
@[simp] theorem bag_mem (S : Profile D ρ N) (i : S.ι p) (j : S.ι x) :
    j ∈ S.bag p i x ↔ S.branch p x j = i := by simp [bag]

@[simp] theorem bag_same (S : Profile D ρ N) (i : S.ι p) : S.bag p i p = {i} := by
  ext; simp

def mean (S : Profile D ρ N) (p : X) (i : S.ι p) (f : S.Values ℝ) (y : X) :=
  avg (S.mult y) (S.bag p i y) (f y)

omit [IsUltrametricDist K] in
theorem mean_congr {a b : S.Values ℝ} (i : S.ι p) (e : ∀ j, S.branch p x j = i → a x j = b x j) :
    S.mean p i a x = S.mean p i b x :=
  avg.congr _ fun j hj => e j ((S.bag_mem _ _).mp hj)

theorem bag_nonempty (S : Profile D ρ N) (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i, (S.bag p i y).Nonempty := by
  let _ := D.top
  filter_upwards [S.onto p] with y hy i
  obtain ⟨j,rfl⟩ := hy i
  exact ⟨j,(S.bag_mem _ _).mpr rfl⟩

variable [FiniteDimensional K W]

omit [IsUltrametricDist K] in
theorem positive (S : Profile D ρ N) (p : X) (i : S.ι p) : 0 < S.mult p i :=
  (S.full _).pos i

omit [IsUltrametricDist K] in
theorem mean_fixed {a : S.Values ℝ} (i : S.ι p) {b : ℝ} (n : (S.bag p i x).Nonempty)
    (h : ∀ j, S.branch p x j = i → a x j = b) : S.mean p i a x = b :=
  (avg.congr _ (s := S.bag p i x) (a := a x) (b := fun _ => b)
    (fun j hj => h j ((S.bag_mem _ _).mp hj))).trans (avg.of_const (S.positive x) n b)

@[simp] theorem mean_self (S : Profile D ρ N) (p : X) (i : S.ι p) (a : S.Values ℝ) :
    S.mean p i a p = a p i := by
  apply mean_fixed i (by simp)
  simp

omit [IsUltrametricDist K] in
theorem mean_dev (S : Profile D ρ N) (p : X) (f : S.Values ℝ) (x : X) (j : S.ι x) {r : ℝ}
    (h : ∀ k, S.branch p x k = S.branch p x j → |f x k - f x j| ≤ r) :
    |S.mean p (S.branch p x j) f x - f x j| ≤ r := by
  have e : (S.bag p (S.branch p x j) x).Nonempty := ⟨j,(S.bag_mem _ _).mpr rfl⟩
  rw [mean,← avg.sub_const (S.positive _) e,← Real.norm_eq_abs]
  exact avg.norm_le (S.positive _) e fun k hk => by
    rw [Real.norm_eq_abs]; exact h k ((S.bag_mem _ _).mp hk)

variable [CharZero K]

theorem mean_tower (S : Profile D ρ N) (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 x, ∀ (a : S.Values ℝ) (i : S.ι p),
      S.mean p i a y = avg (S.mult x) (S.bag p i x) (fun j => S.mean x j a y) := by
  let _ := D.top
  filter_upwards [S.compose p] with x h
  filter_upwards [h,S.branch_mass x] with y hy w a i
  exact avg.flatten (S.branch x y) (by simp only [bag_mem,hy,Function.comp_apply,implies_true,iff_self])
    (S.positive _) w _

def byGroup (S : Profile D ρ N) (p : X) (f : S.Values ℝ) : S.Values ℝ :=
  fun y i => S.mean p (S.branch p y i) f y

theorem mean_covariant (S : Profile D ρ N) (p : X) (g : Γ) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ (a : S.Values ℝ) (i : S.ι p),
      S.mean p i (fun y j => a (g • y) (S.perm g y j)) x =
        S.mean (g • p) (S.perm g p i) a (g • x) := by
  let _ := D.top
  filter_upwards [S.perm_branch g p] with x h a i
  exact avg.reindex (S.perm g x) (fun j => by simp [h j]) (fun j => (S.perm_mass g x j).symm)
    (fun _ _ => rfl)

end Profile

end Tilt
end SphereIntegrality
end
