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
public import LeanK6.SphereIntegrality.WeightProfiles.Mix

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

structure Ready (σ : ℝ) (u : Cut D) : Prop where
  pos : 0 < σ
  inv : ∀ (a : Γ) (x : X), u.val (a • x) = u.val x
  good : let _ := D.top
         ∀ x, (∀ᶠ y in 𝓝 x, u.val y = 0) ∨ (∀ᶠ y in 𝓝 x, T.Zone σ y)

variable [FiniteDimensional K W] [CharZero K] {T : S.Periodic P} (h : T.Ready σ u)
include h

def flatten : S.Periodic P where
  pos := T.pos
  t := T.mix σ u T.t
  d := T.jets σ u
  act := by
    intro g x i
    unfold mix
    rw [h.inv,T.shift_perm]
    exact (T.act g x i).add (Cong.refl _ _)
  reps := by
    let _ := D.top
    dsimp only
    intro x
    rcases h.good x with a|a
    · refine ⟨T.mix σ u (T.lift x),?_⟩
      filter_upwards [T.rep x,a.eventually_nhds] with y r m
      exact ⟨T.mix_cong σ u r.1,T.mix_off u σ r.2 m⟩
    obtain ⟨f,k⟩ := T.aligned a.self_of_nhds
    refine ⟨T.mix σ u f,?_⟩
    filter_upwards [(a.and k).eventually_nhds] with y l
    obtain ⟨_,b,e,_⟩ := l.self_of_nhds
    exact ⟨T.mix_cong σ u b,T.mix_jet u h.pos e
      (l.mono fun _ s => ⟨s.1,s.2.1,s.2.2.2⟩)⟩

theorem flatten_pair {i j : S.ι x} (e : S.gap x i j < σ)
    (r : u.val x = 1 ∨ Cong P (T.t x i) (T.t x j)) :
    Cong P ((flatten h).t x i) ((flatten h).t x j) := by
  let _ := D.top
  change Cong P (T.mix _ _ _ _ _) (T.mix _ _ _ _ _)
  rcases h.good x with b|b
  · have q := b.self_of_nhds
    simp only [q,zero_ne_one,false_or] at r
    simpa only [mix,q,zero_mul,add_zero] using r
  obtain ⟨a,k,m⟩ := b.self_of_nhds.short
  let f : S.Values ℝ := fun y => a ∘ S.branch x y
  have k' : ∀ i, Cong P (f x i) (T.t x i) := by simpa [f]
  have l : ∀ i j, S.gap x i j < σ → |f x i - f x j| < P/2 := by
    intro i j e
    simpa only [f,Function.comp_apply,S.self,id_eq] using (m i j e).trans
      (show P/4 < P/2 by linarith [T.pos])
  apply (T.mix_cong σ u k' i).symm.trans
  suffices eq : T.mix σ u f x i = T.mix σ u f x j by
    rw [eq]; exact T.mix_cong σ u k' j
  apply sub_eq_zero.mp
  rw [T.mix_sub u h.pos b.self_of_nhds k' l e]
  rcases r with r|r
  · simp [r]
  have w := ((k' i).trans (r.trans (k' j).symm)).eq_of_short
    ((l _ _ e).trans (by linarith [T.pos]))
  simp [w]

theorem flat_keep (a : T.Flat x) : (flatten h).Flat x := by
  let _ := D.top
  filter_upwards [a,S.narrow x h.pos] with y k b i j r
  exact flatten_pair h (b i j r) (.inr (k i j r))

theorem flat_new :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, u.val y = 1) → (flatten h).Flat x := by
  let _ := D.top
  dsimp only
  intro a
  filter_upwards [a,S.narrow x h.pos] with y k b i j r
  exact flatten_pair h (b i j r) (.inl k)

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
