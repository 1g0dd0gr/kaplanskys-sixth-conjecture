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
public import LeanK6.SphereIntegrality.WeightProfiles.BranchJet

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

structure Periodic (S : Profile D ρ N) (P : ℝ) where
  pos : 0 < P
  t : S.Values ℝ
  d : S.Values (Covec D.E)
  act : ∀ g x i, Cong P (t (g • x) (S.perm g x i)) (t x i)
  reps : let _ := D.top
         ∀ p, ∃ a : S.Values ℝ, ∀ᶠ y in 𝓝 p,
            (∀ i, Cong P (a y i) (t y i)) ∧ S.BranchJet a d y

variable {P : ℝ}
namespace Periodic
variable (T : S.Periodic P)

def Flat (p : X) : Prop :=
  let _ := D.top
  ∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j → Cong P (T.t y i) (T.t y j)

theorem flat_open :
    let _ := D.top
    IsOpen {p | T.Flat p} := by
  let _ := D.top
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change ∀ᶠ x in 𝓝 p, T.Flat x
  filter_upwards [(show T.Flat p from hp).eventually_nhds,S.compose p] with x k r
  filter_upwards [k,r] with y a b i j e
  apply a
  rw [b,Function.comp_apply,Function.comp_apply,e]

theorem flat_pull (g : Γ) (h : T.Flat (g • p)) : T.Flat p := by
  let _ := D.top
  filter_upwards [((D.smul_cont g).tendsto p).eventually h,S.perm_branch g p] with y h e i j r
  exact (T.act g y i).symm.trans ((h _ _ (by rw [e,e,r])).trans (T.act g y j))

theorem flat_move (g : Γ) (p : X) : T.Flat (g • p) ↔ T.Flat p :=
  ⟨T.flat_pull g,fun h => T.flat_pull g⁻¹ (by simpa using h)⟩

def lift (p : X) := (T.reps p).choose

theorem rep (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, (∀ i, Cong P (T.lift p y i) (T.t y i)) ∧ S.BranchJet (T.lift p) T.d y :=
  (T.reps p).choose_spec

theorem here (p : X) : (∀ i, Cong P (T.lift p p i) (T.t p i)) ∧ S.BranchJet (T.lift p) T.d p := by
  let _ := D.top
  exact (T.rep p).self_of_nhds

variable [FiniteDimensional K W]

theorem flat_eq (h : T.Flat p) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i j, S.branch p y i = S.branch p y j → T.lift p y i = T.lift p y j := by
  let _ := D.top
  filter_upwards [h,T.rep p,(T.here p).2.cont (half_pos T.pos)] with y hy ry u i j k
  apply ((ry.1 i).trans ((hy _ _ k).trans (ry.1 j).symm)).eq_of_short
  have q := u i
  rw [k] at q
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add q (by rw [abs_sub_comm]; exact u j)).trans_eq
    (add_halves P))

def weight (h : ∀ p, T.Flat p) : Weight S P where
  pos := T.pos
  r p i := S.mean p i (T.lift p)
  d := T.d
  deriv p i := (T.here p).2.deriv i
  localize := by
    let _ := D.top
    dsimp only
    intro p
    filter_upwards [T.flat_eq (h p),T.rep p,S.bag_nonempty p] with y l r n i
    rw [S.mean_self,mean_fixed _ (n _) (fun j hj => l j i hj)]
    exact (r.1 i).trans ((T.here y).1 i).symm
  act := by
    intro g x i
    rw [S.mean_self,S.mean_self]
    exact ((T.here _).1 _).trans ((T.act g x i).trans ((T.here _).1 _).symm)

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
