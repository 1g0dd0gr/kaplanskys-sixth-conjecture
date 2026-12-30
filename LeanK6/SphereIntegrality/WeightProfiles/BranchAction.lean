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
public import LeanK6.SphereIntegrality.WeightProfiles.Profile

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
namespace Profile
variable (S : Profile D ρ N) {x p q : X} {z : D.E}

open Chart
def rotated (g : Γ) (x : X) (i : S.ι (g • x)) : Covec D.E :=
  (S.α (g • x) i).comp (diff D (g • x) g x 0)

omit [IsUltrametricDist K] in
theorem rotated_inj (g : Γ) (x : X) : Function.Injective (S.rotated g x) := by
  intro i j e
  apply S.inj
  ext u
  have := S.plain
  obtain ⟨v,rfl⟩ := (origin D x g).2.2.1 u
  exact congrArg (fun f : Covec _ => f v) e

theorem transport (g : Γ) (x : X) :
    ∃ f : S.ι x ≃ S.ι (g • x), (∀ i, S.rotated g x (f i) = S.α x i) ∧
      ((S.parts x).move (linear ρ g)).Refines (S.parts (g • x)) (N (g • x)) f := by
  let L := linear ρ g
  let A := fun z => Bld.act L (N (D.c x z))
  have := S.plain
  obtain ⟨a,b,_,_,h⟩ := origin D x g
  have e : (S.parts (g • x)).Strict A 0 (S.rotated g x) := by
    apply ((S.strict (g • x)).comp b a).congr
    filter_upwards [h] with z hz
    simp only [Function.comp_apply,A,← hz,← push_base S.act,L]
  have k := (S.strict x).push L
  have m := (S.full x).move L
  obtain ⟨f,r,l⟩ := e.refinement (S.rotated_inj _ _) k m
  have g₀ : Function.Bijective f := by
    refine ⟨fun i j h => S.inj x ?_,l.surjective k.ortho.self_of_nhds (S.full _)⟩
    rw [← r i,← r j,h]
  refine ⟨Equiv.ofBijective f g₀,r,?_⟩
  have z : A 0 = N (g • x) := by simp only [A,D.centre,L,← push_base S.act]
  rwa [z] at l

def perm (g : Γ) (x : X) := (S.transport g x).choose

theorem perm_form (g : Γ) (x : X) (i : S.ι x) :
    S.rotated g x (S.perm g x i) = S.α x i := (S.transport g x).choose_spec.1 i

theorem perm_refines (g : Γ) (x : X) :
    ((S.parts x).move (linear ρ g)).Refines (S.parts (g • x)) (N (g • x)) (S.perm g x) :=
  (S.transport g x).choose_spec.2

theorem pushed (g : Γ) (x : X) :
    ((S.parts x).move (linear ρ g)).Ortho (N (g • x)) := by
  rw [push_base S.act]
  exact (S.base x).push _

theorem perm_branch (g : Γ) (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ i, S.branch (g • p) (g • x) (S.perm g x i) = S.perm g p (S.branch p x i) := by
  let _ := D.top
  have c := (D.smul_cont g).tendsto p
  have k := (S.perm_refines g p).near (S.pushed _ _) (S.base _) (S.near _)
  filter_upwards [S.refinement p,S.ortho p,c.eventually k,c.eventually (S.refinement (g • p)),
    c.eventually (S.ortho (g • p))] with x f o a b u i
  have h := f.push (linear ρ g)
  have j := o.push (linear ρ g)
  rw [← push_base S.act] at h j
  have t := ((S.perm_refines g x).trans b (S.base _) u).unique (h.trans a j u)
    ((S.full _).move _) u
  exact congrFun t i

theorem perm_mass [FiniteDimensional K W] [CharZero K] (g : Γ) (x : X) (i : S.ι x) :
    (S.parts (g • x)).mass (S.perm g x i) = (S.parts x).mass i := by
  classical
  rw [(S.perm_refines g x).mass_eq (S.pushed g x) (S.base _)]
  simp [Pieces.move_mass,Finset.sum_filter]

theorem branch_mass [FiniteDimensional K W] [CharZero K] (p : X) [DecidableEq (S.ι p)] :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ i, (S.parts p).mass i =
      ∑ k ∈ Finset.univ.filter (fun j => S.branch p x j = i), (S.parts x).mass k := by
  let _ := D.top
  filter_upwards [S.refinement p,S.ortho p] with x h o
  exact h.mass_eq (S.base _) o

end Profile

end Tilt
end SphereIntegrality
end
