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
public import LeanK6.SphereIntegrality.LocalDecompositions.FromForm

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
variable {K W : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] [CharZero K] [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W}
    [MeasurableSpace D.E] [BorelSpace D.E]

theorem profile_nontrivial [∀ u, Subsingleton (D.chart u).G] [Nontrivial D.E] (p : 0 < n) (U : EMap D n ρ) :
    Nonempty (Profile D ρ U.u) := by
  have h (x : X) :=
    Block.exists_decomposition p ((U.centre_form x).choose)
  choose k B a q e i f r using h
  have : ∀ x, Nonempty (Fin (k x)) := fun x => ⟨⟨0,q x⟩⟩
  refine ⟨⟨fun x => Fin (k x),B,a,i,f,fun x => (Fintype.card_fin _).le.trans (e x),r,?_,U.equi,fun _ => inferInstance⟩⟩
  obtain ⟨C,c,b⟩ := U.lip
  refine ⟨C,c,fun x => (r x).le_of_log (f x) c ?_⟩
  filter_upwards [b x] with z hz u hu
  simp only [D.centre,logN,sub_zero]
  have y := (Bld.log_lip _ _ hu).trans hz
  rw [Real.dist_eq] at y
  exact (le_abs_self _).trans y

section Point
variable [Subsingleton D.E]

def pointParts (K W : Type) [Field K] [AddCommGroup W] [Module K W] : Pieces K W Unit where
  atIndex _ := LinearMap.id
  idem := by intros; rfl
  disj := by intro i j e; exact (e (Subsingleton.elim _ _)).elim
  total := by simp

omit [CharZero K] in
theorem profile_point [∀ u, Subsingleton (D.chart u).G] (p : 0 < n) (U : EMap D n ρ) : Nonempty (Profile D ρ U.u) := by
  refine ⟨⟨fun _ => Unit,fun _ => pointParts K W,
    fun _ _ => 0,fun _ => Function.injective_of_subsingleton _,?_,fun _ => by simpa using (show 1 ≤ n from p),
    ?_,⟨0,le_rfl,by simp⟩,U.equi,fun _ => inferInstance⟩⟩
  · intro x i
    let j : Fin n := ⟨0,p⟩
    exact ⟨U.b₀ j,⟨_,rfl⟩,U.b₀.ne_zero j⟩
  · intro x ε e
    refine ⟨_,univ_mem,⟨fun _ _ _ _ => le_rfl,?_⟩⟩
    intro y _ z _ i u _ _
    simp [Subsingleton.elim y z]

omit [MeasurableSpace D.E] [BorelSpace D.E] [ProperSpace K] [CharZero K] in
theorem weights_point {N : X → Bld K W n} (S : Profile D ρ N) : HasWeights S := by
  have eq (x : X) (i : S.ι x) : S.α x i = 0 := by
    ext v
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  let T : Weight S 1 :=
    ⟨one_pos,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => hasStrictFDerivAt_const _ _,
      fun _ => .of_forall fun _ _ => .refl _ _,fun _ _ _ => .refl _ _⟩
  refine ⟨0,le_rfl,fun _ _ _ => ⟨1,one_pos,fun _ _ => ⟨T,fun x => ⟨?_,?_⟩⟩⟩⟩
  · intro i; simp [eq,T]
  intro i j
  exact ⟨0,le_rfl,by simp [eq,T]⟩

end Point

open Polar

def HarmonicWeights : Prop :=
  ∀ {G Y : Type} [Group G] [MulAction G Y] [Group.FG G] [Nonempty Y]
    (A : ClosedHermitianForm G Y) [MeasurableSpace A.E] [BorelSpace A.E] [Nontrivial A.E],
    Covered A → ∀ {m : ℕ} [NeZero m] (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [ProperSpace L] [CharZero L] (B : G →* Sq m L),
    ∀ U : EMap A m (operator B), ∀ S : Profile A (operator B) U.u, HasWeights S

theorem tilts_of_weights (h : HarmonicWeights) : HarmonicTilts := by
  intro G Y _ _ _ _ A _ _ cov m _ L _ _ _ _ B U
  have := cov.1
  rcases subsingleton_or_nontrivial A.E with p|p
  · obtain ⟨S⟩ := profile_point (NeZero.pos _) U
    exact (weights_point S).tilts cov
  obtain ⟨S⟩ := profile_nontrivial (NeZero.pos _) U
  exact (h A cov L B U S).tilts cov

end Tilt
end SphereIntegrality
end
