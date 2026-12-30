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
public import LeanK6.SphereIntegrality.PeriodicWeights.LocalWeights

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

def HasWeights (S : Profile D ρ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ P : ℝ, 0 < P ∧
    ∀ η : ℝ, 0 < η → ∃ T : Weight S P, ∀ x,
      (∀ i, ‖S.α x i - T.d x i‖ ≤ δ*C) ∧ PairControl δ η (S.α x) (T.d x)

namespace Weight
open Chart
variable {S : Profile D ρ N} {P : ℝ} (T : Weight S P) {x p : X} {z : D.E}

theorem models {R δ η : ℝ} (d : 0 < δ) (h : δ ≤ 1) (u : 0 ≤ η)
    (k : R * freq P * η ≤ δ/16)
    (a : ∀ x, PairControl δ η (S.α x) (T.d x)) :
    let _ := D.top
    Models ρ N T.model R := by
  let _ := D.top
  refine ⟨fun _ => rfl,S.act,T.regular,T.similar,T.translate,fun x v hv => ?_⟩
  refine ⟨D.E,inferInstance,inferInstance,D.c x,D.centre x,?_,
    (T.centerJet x).ordered T.pos d h u (a _) (S.inj x) v ?_⟩
  · filter_upwards [ball_mem_nhds _ (D.pos x)] with y hy using D.nhds_chart x hy
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv.le (freq_pos T.pos).le) u).trans k

theorem controls {B δ R : ℝ} (d : 0 ≤ δ) (b : 0 ≤ B)
    (h : ∀ x i, ‖S.α x i‖ ≤ B) (a : ∀ x i, ‖S.α x i - T.d x i‖ ≤ δ*B)
    (k : z ∈ ball 0 (D.r p)) (w : ‖atPoint D p z‖ ≤ 2) :
    let M := (T.model (D.c p z)).pull (D.c p)
    M.Lifted z P ∧ M.Tuned z P R (B*2) δ := by
  refine ⟨(T.localJet k).lifted,(T.localJet k).tuned T.pos ?_ ?_⟩
  · intro i
    exact ((S.α (D.c p z) i).opNorm_comp_le _).trans
      (mul_le_mul (h _ i) w (norm_nonneg _) b)
  intro i
  change ‖(S.α (D.c p z) i).comp (atPoint D p z) -
    (T.d (D.c p z) i).comp (atPoint D p z)‖ ≤ _
  rw [← ContinuousLinearMap.sub_comp,← mul_assoc]
  exact ((S.α (D.c p z) i - T.d (D.c p z) i).opNorm_comp_le _).trans
    (mul_le_mul (a _ _) w (norm_nonneg _) (mul_nonneg d b))

end Weight

section
open Polar
variable {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K']
  {A : Γ →* Sq n K'} {N' : X → Bld K' (Vec n K') n} {S : Profile D (operator A) N'}

def precision (i : ℕ) := 1/((i:ℝ)+1)

theorem precision_pos (i : ℕ) : 0 < precision i := by unfold precision; positivity

theorem precision_le (i : ℕ) : precision i ≤ 1 := (div_le_one (by positivity)).mpr (by simp)

theorem HasWeights.prepared (w : HasWeights S) : Nonempty (Prepared D A N' precision) := by
  have := S.plain
  let _ := D.top
  obtain ⟨C,c,h⟩ := w
  obtain ⟨M,m,l⟩ := S.bound
  let B := max C M
  have b : 0 ≤ B := c.trans (le_max_left _ _)
  choose P p q using fun i => h _ (precision_pos i) (precision_le i)
  let R i := wideRadius n (reachRadius n (P i) (i:ℕ))
  have k (i : ℕ) : 0 < R i := by
    have z := reachRadius_pos n (p i) (Nat.cast_nonneg (α := ℝ) i)
    exact z.trans (wide_large _ z.le)
  let η i := precision i / 16 / (R i * freq (P i))
  have u (i : ℕ) : 0 < η i := div_pos (div_pos (precision_pos i) (by norm_num))
    (mul_pos (k i) (freq_pos (p i)))
  choose T t using fun i => q i _ (u i)
  refine ⟨P,p,fun i => (T i).model,?_,fun _ => S.card,?_⟩
  · dsimp only
    intro i
    refine (T i).models (precision_pos i) (precision_le i) (u i).le ?_ (fun x => (t i x).2)
    exact le_of_eq (mul_div_cancel₀ (precision i / 16) (mul_pos (k i) (freq_pos (p i))).ne')
  intro x
  obtain ⟨r,e,j,z⟩ := Chart.small D x
  refine ⟨r,e,j,B*2,by positivity,fun i y hy => ?_⟩
  exact (T i).controls (precision_pos i).le b (fun x k => (l x k).trans (le_max_right _ _))
    (fun x k => ((t i x).1 k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (precision_pos i).le)) (ball_subset_ball j hy) (z _ hy)

theorem HasWeights.tilts [Nonempty X] (w : HasWeights S) (cov : Covered D) : HasTilts A ∅ := by
  obtain ⟨H⟩ := w.prepared
  exact H.tilts precision_pos tendsto_one_div_add_atTop_nhds_zero_nat cov

end

end Tilt
end SphereIntegrality
end
