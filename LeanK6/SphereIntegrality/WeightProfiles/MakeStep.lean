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
public import LeanK6.SphereIntegrality.PeriodicWeights.Combine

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
variable {m : ℕ} {δ η τ r : ℝ}
open Cut
variable [FiniteDimensional K W]

def Suitable (σ r τ : ℝ) (b : Bump D) : Prop :=
  let _ := D.top
  ∀ x ∈ b.carrier, (∀ᶠ y in 𝓝 x, T.Patch σ r y) ∧ T.Slow σ τ x (b.grad x)

theorem suitable (s : 0 < σ) (k : S.Separated p (4*σ)) (w : 0 < r) (a : 0 < τ) :
    let _ := D.top
    ∃ b : Bump D, T.Suitable σ r τ b ∧ ∀ᶠ y in 𝓝 p, b.val y = 1 := by
  have := S.plain
  let _ := D.top
  obtain ⟨C,c,h⟩ := T.patch s k w
  have q := h.eventually_nhds
  obtain ⟨b,e,l,d⟩ := Bump.exists_slow D p (div_pos a c) _ q
  refine ⟨b,?_,e⟩
  intro x hx
  have f := l x hx
  refine ⟨f.mono (fun _ z => z.1),?_⟩
  intro i j g
  have m := (le_div_iff₀ c).mp (d x)
  refine (mul_le_mul_of_nonneg_right (f.self_of_nhds.2 i j g) (norm_nonneg _)).trans ?_
  calc
    _ = (‖b.grad x‖ * ‖Chart.back D p x‖ * C) * S.gap x i j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right m (norm_nonneg _)

omit [FiniteDimensional K W] in
theorem suitable_move {A : Bumps D} (l : ∀ i, T.Suitable σ r τ (A.b i)) {j : A.J}
    (e : j ∈ A.live x) :
    let _ := D.top
    (∀ᶠ y in 𝓝 x, T.Patch σ r y) ∧ T.Slow σ τ x ((A.cut j).grad x) := by
  let _ := D.top
  obtain ⟨z,d⟩ := l j.2 _ ((A.mem_live j).mp e)
  exact ⟨(((D.smul_cont j.1).tendsto x).eventually z).mono fun _ h => T.patch_pull j.1 h,
    d.pull j.1 (A.norm_grad j x)⟩

omit [FiniteDimensional K W] in
theorem empty_off {A : Bumps D} {t : ℝ} (a : 0 < t) (e : A.live x = ∅) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, (A.combine a).val y = 0 := by
  let _ := D.top
  filter_upwards [A.live_near x] with y h
  exact A.combine_off a (Finset.subset_empty.mp (e ▸ h))

omit [FiniteDimensional K W] in
theorem global_step (s : 0 < σ) (a : 0 < τ) {A : Bumps D}
    (l : ∀ i, T.Suitable σ r (τ/(2*B)) (A.b i)) {t : ℝ} (b : 0 < t)
    (w : ∀ x, ((A.live x).card : ℝ) ≤ t/2) :
    T.Step σ r τ (A.combine b) := by
  let _ := D.top
  have key (x) : (∀ᶠ y in 𝓝 x, (A.combine b).val y = 0) ∨ (∀ᶠ y in 𝓝 x, T.Patch σ r y) := by
    rcases (A.live x).eq_empty_or_nonempty with h|⟨j,h⟩
    · exact .inl (empty_off b h)
    exact .inr (T.suitable_move l h).1
  refine ⟨⟨s,A.combine_inv b,fun x => (key x).imp_right (fun k => k.mono fun _ z => z.1)⟩,
    fun x h => ?_,fun x h => ?_,fun x i j g => ?_⟩
  · exact ((key x).resolve_left (fun z => h z.self_of_nhds)).self_of_nhds.2
  · exact ((key x).resolve_left (fun z => h ((A.combine b).off z))).self_of_nhds.2
  have p := Bpos
  have n : 0 ≤ S.gap x i j := norm_nonneg _
  have e := A.combine_bound b (w x) (abs_nonneg (central P (T.t x i - T.t x j)))
    (show 0 ≤ τ/(2*B)*S.gap x i j by positivity)
    (fun k hk => (T.suitable_move l hk).2 i j g)
  exact e.trans_eq (by field_simp)

theorem get_step (s : 0 < σ) (k : ∀ p ∈ T.Level m, S.Separated p (4*σ)) (w : 0 < r)
    (a : 0 < τ) :
    let _ := D.top
    ∃ u : Cut D, T.Step σ r τ u ∧ ∀ p ∈ T.Level m, ∀ᶠ y in 𝓝 p, u.val y = 1 := by
  have := S.plain
  let _ := D.top
  have z := Bpos
  obtain ⟨A,h,l⟩ := Bumps.cover D (T.Level m) (T.Suitable σ r (τ/(2*B)))
    (fun g y => (T.level_move m g y).mpr) (T.level_closed m)
    (fun p e => T.suitable s (k p e) w (by positivity))
  obtain ⟨t,b,f⟩ := A.choose_t
  refine ⟨A.combine b,T.global_step s a l b f,?_⟩
  intro p e
  obtain ⟨j,c⟩ := h p e
  exact c.mono fun _ g => A.combine_one b g

variable [CharZero K]

theorem advance {q c : ℝ} (h : T.Done m) (f : T.Control δ q η) (k : 0 ≤ δ) (l : δ ≤ 1)
    (z : 0 ≤ η) (a : η ≤ 1) (tr : 0 < τ) (b : τ ≤ 1) (v : 0 < c) :
    ∃ T' : S.Periodic P, T'.Done (m+1) ∧ T'.Control δ (q+c) (η+τ) := by
  let _ := D.top
  obtain ⟨σ,s,e⟩ := T.split h
  let r := min (c/5) (τ*σ/10)
  have p : 0 < r := by unfold r; positivity
  have w : 10*r ≤ τ*σ := by unfold r; linarith [min_le_right (c/5) (τ*σ/10)]
  have d : 5*r ≤ c := by unfold r; linarith [min_le_left (c/5) (τ*σ/10)]
  obtain ⟨u,y,j⟩ := T.get_step s e p tr
  refine ⟨flatten y.toReady,?_,step_control y f k l z a tr.le b p.le w d⟩
  intro x hx
  by_cases g : T.Flat x
  · exact flat_keep y.toReady g
  exact flat_new y.toReady (j x ⟨hx,g⟩)

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
