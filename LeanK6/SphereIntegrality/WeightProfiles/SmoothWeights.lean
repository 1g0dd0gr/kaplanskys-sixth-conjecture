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
public import LeanK6.SphereIntegrality.WeightProfiles.MakeStep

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
variable [FiniteDimensional K W] [CharZero K]

theorem repeat_steps {b c : ℝ} (f : T.Control δ b 0) (k : 0 ≤ δ) (l : δ ≤ 1)
    (t : 0 < τ) (q : τ ≤ 1) (v : 0 < c) (m : ℕ) (h : m * τ ≤ 1) :
    ∃ Y : S.Periodic P, Y.Done m ∧ Y.Control δ (b+m*c) (m*τ) := by
  induction m with
  | zero =>
    refine ⟨T,fun x e => False.elim ((Fintype.card_pos (α := S.ι x)).not_ge e),?_⟩
    simpa using f
  | succ m ih =>
    have z : (m:ℝ)*τ ≤ 1 := by push_cast at h; linarith
    obtain ⟨U,a,e⟩ := ih z
    simpa only [Nat.cast_succ,add_mul,one_mul,← add_assoc] using
      U.advance a e k l (by positivity) z t q v

theorem finalize {b : ℝ} (f : T.Control δ b 0) (k : 0 < δ) (l : δ ≤ 1) (e : 0 < η) :
    ∃ U : Weight S P, ∀ x,
      (∀ i, ‖S.α x i - U.d x i‖ ≤ b+δ) ∧ PairControl δ η (S.α x) (U.d x) := by
  let τ := min η 1 / ((n:ℝ)+1)
  let c := δ / ((n:ℝ)+1)
  have t : 0 < τ := by unfold τ; positivity
  have v : 0 < c := by unfold c; positivity
  have m : ((n:ℝ)+1)*τ = min η 1 := by unfold τ; field_simp
  have s : ((n:ℝ)+1)*c = δ := by unfold c; field_simp
  have a : (n:ℝ)*τ ≤ min η 1 := by linarith
  have b' : (n:ℝ)*c ≤ δ := by linarith
  have u : τ ≤ 1 := (div_le_self (by positivity : 0 ≤ min η 1)
    (by simp : (1:ℝ) ≤ (n:ℝ)+1)).trans (min_le_right _ _)
  obtain ⟨Y,h,f⟩ := T.repeat_steps f k.le l t u v n (a.trans (min_le_right _ _))
  refine ⟨Y.weight (fun x => h x (S.card x)),fun x =>
    ⟨fun i => (f.single x i).trans (by gcongr),fun i j => ?_⟩⟩
  obtain ⟨r,y,_,g⟩ := (f.pair x i j).weak (a.trans (min_le_left _ _))
  exact ⟨r,y,g⟩

end Periodic

def Initial (S : Profile D ρ N) (δ : ℝ) : Prop :=
  ∃ (P : ℝ) (T : S.Periodic P),
    (∀ x i, ‖T.d x i - bend δ (S.α x i)‖ ≤ δ) ∧
    ∀ x i j, ‖(T.d x i - T.d x j) - bend δ (S.α x i - S.α x j)‖ ≤ δ/16 * S.gap x i j

theorem weights_of_initial [FiniteDimensional K W] [CharZero K]
    (a : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → S.Initial δ) : HasWeights S := by
  obtain ⟨C,c,m⟩ := S.bound
  refine ⟨C+2,by positivity,?_⟩
  intro δ k l
  obtain ⟨P,T,g,e⟩ := a δ k l
  have u : T.Control δ (δ*C+δ) 0 := by
    refine ⟨fun x i => ?_,fun x i j => ClosePair.start (e x i j)⟩
    have w := g x i
    rw [norm_sub_rev] at w
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((bend_dist k.le _).trans (mul_le_mul_of_nonneg_left (m x i) k.le)) w)
  refine ⟨P,T.pos,?_⟩
  intro η h
  rw [show δ*(C+2) = δ*C+δ+δ by ring]
  exact T.finalize u k l h

end Profile

end Tilt
end SphereIntegrality
end
