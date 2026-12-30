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
public import LeanK6.SphereIntegrality.FamiliesOfForms.LocalPrimitive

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
variable (S : Profile D ρ N) {p : X} {z : D.E}
open Chart
variable [FiniteDimensional K W] [CharZero K]
  (δ : ℝ) (F : (S.localFamily p).Values ℂ)

theorem hol_gap (k : ‖atPoint D p z‖ ≤ 2) (i j : S.ι (D.c p z)) :
    ‖(S.localFamily p).ξ z i - (S.localFamily p).ξ z j‖ ≤
      ‖holL (E := D.E)‖ * (S.gap (D.c p z) i j * 2) := by
  change ‖holL (S.localForm p z i) - holL (S.localForm p z j)‖ ≤ _
  rw [← map_sub,localForm,localForm,← ContinuousLinearMap.sub_comp]
  exact (holL.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((S.α (D.c p z) i - S.α (D.c p z) j).opNorm_comp_le (atPoint D p z)).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _))) (norm_nonneg (holL (E := D.E))))

theorem realise_thin (k : z ∈ ball 0 (D.r p)) (v : ∀ᶠ y in 𝓝 z, ‖atPoint D p y‖ ≤ 2)
    (h : (S.localFamily p).Estimate F z) : S.Thin (S.realise δ F) (D.c p z) := by
  have := S.plain
  let _ := D.top
  obtain ⟨C,a,b⟩ := h
  obtain ⟨B,c,m⟩ := Chart.inverse_lip k
  refine ⟨‖blend δ‖*C*B*‖holL (E := D.E)‖*2,by positivity,?_⟩
  rw [← D.nhds_chart p k,eventually_map]
  filter_upwards [v,b,m,isOpen_ball.mem_nhds k] with y q d g l i j e
  rw [S.realise_on δ F l,← map_sub,← Real.norm_eq_abs]
  apply ((blend δ).le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left (d i j e) (norm_nonneg _)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left g a) (S.hol_gap q i j) (norm_nonneg _) (by positivity)) (norm_nonneg _))
  exact le_of_eq (by ring)

theorem realise_local (h : (S.localFamily p).IntegrableAt 0) : ∃ f, S.Primitive δ f p := by
  have := S.plain
  let _ := D.top
  obtain ⟨G,t⟩ := h
  refine ⟨S.realise δ G,?_⟩
  unfold Primitive
  dsimp only
  rw [← center D p,eventually_map]
  filter_upwards [t,(Chart.bounds D p).eventually_nhds] with z k l
  have w := l.self_of_nhds.1
  exact ⟨fun i => S.realise_deriv δ G w i (k.1 i),S.realise_thin δ G w (l.mono fun _ b => b.2.1) k.2⟩

theorem local_weights (h : ∀ p, (S.localFamily p).IntegrableAt 0) : HasWeights S :=
  weights_of_primitives (fun δ _ _ x => S.realise_local δ (h x))

end Profile

def PrimitiveTheorem : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E],
    ∀ A : FormFamily E, A.Holomorphic → (0:E) ∈ A.U → A.IntegrableAt 0

theorem tilts_of_primitive (a : PrimitiveTheorem) : HarmonicTilts := by
  apply tilts_of_weights
  intro G Y _ _ _ _ M _ _ _ _ m _ L _ _ _ _ B U T
  exact T.local_weights (fun x => a (T.localFamily x)
    (T.holomorphic U (NeZero.pos m) x) (mem_ball_self (M.pos x)))

end Tilt
end SphereIntegrality
end
