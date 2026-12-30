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
public import LeanK6.SphereIntegrality.WeightProfiles.Zones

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
open scoped Classical
structure Test (D : ClosedHermitianForm Γ X) where
  val : X → ℝ
  grad : X → Covec D.E
  deriv : ∀ x, Deriv D val (grad x) x

structure Cut (D : ClosedHermitianForm Γ X) extends Test D where
  nonneg : ∀ x, 0 ≤ val x
  le : ∀ x, val x ≤ 1

namespace Test
variable {x : X} (t : Test D)

theorem off {v : ℝ} :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, t.val y = v) → t.grad x = 0 := by
  let _ := D.top
  dsimp only
  intro h
  exact ((t.deriv x).congr (g := fun _ => v) h).unique (Deriv.const D x v)

end Test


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

def mix (σ : ℝ) (u : Cut D) (a : S.Values ℝ) : S.Values ℝ :=
  fun y i => a y i + u.val y * T.shift σ y i

def adjust (σ : ℝ) (u : Cut D) : S.Values (Covec D.E) := fun y i =>
  u.val y • (avg (S.mult y) (pool S σ y i) (T.d y) - T.d y i) + T.shift σ y i • u.grad y

def jets (σ : ℝ) (u : Cut D) : S.Values (Covec D.E) := T.d + T.adjust σ u

theorem mix_cong (σ : ℝ) (u : Cut D) {y : X} (k : ∀ i, Cong P (f y i) (T.t y i)) :
    ∀ i, Cong P (T.mix σ u f y i) (T.mix σ u T.t y i) :=
  fun i => (k i).add (Cong.refl _ _)

variable [FiniteDimensional K W]

theorem mix_sub (u : Cut D) (s : 0 < σ) (h : T.Zone σ x)
    (k : ∀ i, Cong P (f x i) (T.t x i)) (r : ∀ i j, S.gap x i j < σ → |f x i - f x j| < P/2)
    {i j : S.ι x} (q : S.gap x i j < σ) :
    T.mix σ u f x i - T.mix σ u f x j = (1-u.val x) * (f x i - f x j) := by
  unfold mix
  rw [add_sub_add_comm,← mul_sub,T.shift_sub s h q,central_eq ((k i).sub (k j)) (r i j q)]
  ring

theorem mix_thin (u : Cut D) (s : 0 < σ) (a : S.Thin f x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, T.Zone σ y ∧ (∀ i, Cong P (f y i) (T.t y i)) ∧
      ∀ i j, S.gap y i j < σ → |f y i - f y j| < P/2) → S.Thin (T.mix σ u f) x := by
  let _ := D.top
  dsimp only
  intro k
  apply a.smaller
  filter_upwards [k,S.narrow x s] with y h l i j e
  rw [T.mix_sub u s h.1 h.2.1 h.2.2 (l i j e),abs_mul,abs_of_nonneg (sub_nonneg.mpr (u.le _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (u.nonneg y))

omit [FiniteDimensional K W] in
theorem mix_off (u : Cut D) (σ : ℝ) (h : S.BranchJet f T.d x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, u.val y = 0) → S.BranchJet (T.mix σ u f) (T.jets σ u) x := by
  let _ := D.top
  dsimp only
  intro e
  refine h.congr ?_ ?_
  · filter_upwards [e] with y k
    ext
    simp [mix,k]
  ext
  simp [jets,adjust,e.self_of_nhds,u.off e]

variable [CharZero K]

theorem mix_mean (u : Cut D) (s : 0 < σ) (h : T.Zone σ x) (i : S.ι x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, (∀ j, Cong P (f y j) (T.t y j)) ∧
      ∀ j k, S.gap y j k < σ → |f y j - f y k| < P/2) →
    ∀ᶠ y in 𝓝 x, S.mean x i (T.mix σ u f) y = S.mean x i f y + u.val y *
      (avg (S.mult x) (pool S σ x i) (fun j => S.mean x j f y) - S.mean x i f y) := by
  let _ := D.top
  dsimp only
  intro r
  filter_upwards [r,h.stable,S.bag_nonempty x,S.branch_mass x] with y a k b m
  let A := avg (S.mult x) (pool S σ x i) (fun j => S.mean x j f y)
  have w (j : S.ι y) (e : S.branch x y j = i) :
      T.shift σ y j = A - f y j := by
    rw [T.shift_eq s a.1 a.2]
    congr 1
    exact avg.flatten (S.branch x y) (fun l => by simp only [mem_pool,k,e]) (S.positive _) m _
  let z : S.Values ℝ := fun y => f y + u.val y • ((fun _ => A) - f y)
  have l : S.mean x i (T.mix σ u f) y = S.mean x i z y := by
    apply mean_congr
    intro j e
    simp only [mix,z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,w j e]
  rw [l,mean,mean]
  unfold z
  rw [map_add,map_smul,map_sub,avg.of_const (S.positive y) (b i),smul_eq_mul]

theorem mix_jet (u : Cut D) (s : 0 < σ) (a : S.BranchJet f T.d x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, T.Zone σ y ∧ (∀ i, Cong P (f y i) (T.t y i)) ∧
      ∀ i j, S.gap y i j < σ → |f y i - f y j| < P/2) →
    S.BranchJet (T.mix σ u f) (T.jets σ u) x := by
  let _ := D.top
  dsimp only
  intro k
  refine ⟨fun i => ?_,T.mix_thin u s a.thin k⟩
  obtain ⟨h,b,m⟩ := k.self_of_nhds
  have ad := avg.deriv (f := fun j => S.mean x j f) (d := T.d x) (S.mult x) (pool S σ x i)
    (fun j _ => a.deriv j)
  have q := (a.deriv i).add ((u.deriv x).mul (ad.sub (a.deriv i)))
  change Deriv D _ (T.d x i + (u.val x • _ + T.shift σ x i • _)) x
  rw [T.shift_eq s b m]
  simp only [S.mean_self] at q
  exact q.congr ((T.mix_mean u s h i (k.mono fun _ c => c.2)).mono fun _ r => r.symm)

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
