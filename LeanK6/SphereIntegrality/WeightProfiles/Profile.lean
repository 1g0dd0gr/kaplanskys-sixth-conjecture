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
public import LeanK6.SphereIntegrality.NormDeformations.CoordinateBounds
public import LeanK6.SphereIntegrality.LocalDecompositions.Multiplicity
public import LeanK6.SphereIntegrality.NormDeformations.Jet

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

structure Profile (D : ClosedHermitianForm Γ X) (ρ : Γ →* End K W) (N : X → Bld K W n) where
  ι : X → Type
  [fin : ∀ x, Fintype (ι x)]
  [ne : ∀ x, Nonempty (ι x)]
  parts : ∀ x, Pieces K W (ι x)
  α : ∀ x, ι x → Covec D.E
  inj : ∀ x, Function.Injective (α x)
  full : ∀ x, (parts x).Full
  card : ∀ x, Fintype.card (ι x) ≤ n
  strict : ∀ x, (parts x).Strict (N ∘ D.c x) 0 (α x)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, ‖α x i‖ ≤ C
  act : ∀ g x u, (N (g • x)).val (ρ g u) = (N x).val u
  plain : ∀ x, Subsingleton (D.chart x).G

attribute [instance] Profile.fin Profile.ne

namespace Profile
variable (S : Profile D ρ N) {x p q : X} {z : D.E}

open Chart

def localForm (p : X) (z : D.E) (i : S.ι (D.c p z)) : Covec D.E :=
  (S.α (D.c p z) i).comp (atPoint D p z)

omit [IsUltrametricDist K] in
theorem chart_strict (h : z ∈ ball 0 (D.r p)) :
    (S.parts (D.c p z)).Strict (N ∘ D.c p) z (S.localForm p z) := by
  have := S.plain
  apply ((S.strict (D.c p z)).comp (at_point h).2 (shift_zero _ _ _)).congr
  have k := change_smooth (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) h
    (by rw [D.centre,one_smul])
  filter_upwards [k] with y hy
  simp only [Function.comp_apply,← hy.2.2,one_smul]

omit [IsUltrametricDist K] in
theorem local_inj (h : z ∈ ball 0 (D.r p)) : Function.Injective (S.localForm p z) := by
  intro i j e
  apply S.inj
  ext u
  have := S.plain
  obtain ⟨v,rfl⟩ := (at_point h).1 u
  exact congrArg (fun f : Covec _ => f v) e

include S in
theorem near (x : X) :
    let _ := D.top
    NearNorm N (𝓝 x) (N x) := by
  let _ := D.top
  dsimp only
  intro ε h
  have k := (S.strict x).near ε h
  simp only [Function.comp_apply,D.centre] at k
  rw [← center D x,eventually_map]
  exact k

omit [IsUltrametricDist K] in
theorem ortho (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, (S.parts p).Ortho (N x) := by
  let _ := D.top
  dsimp only
  rw [← center D p,eventually_map]
  exact (S.strict p).ortho

omit [IsUltrametricDist K] in
theorem base (p : X) : (S.parts p).Ortho (N p) := by
  let _ := D.top
  exact (S.ortho p).self_of_nhds

def branch (p x : X) : S.ι x → S.ι p :=
  open Classical in if h : ∃ f, (S.parts x).Refines (S.parts p) (N x) f then
    h.choose else fun _ => Classical.arbitrary _

theorem branch_def {f : S.ι x → S.ι p}
    (h : (S.parts x).Refines (S.parts p) (N x) f) (o : (S.parts p).Ortho (N x)) :
    S.branch p x = f := by
  have a : ∃ f, (S.parts x).Refines (S.parts p) (N x) f := ⟨f,h⟩
  rw [branch,dite_eq_left a]
  exact a.choose_spec.unique h (S.full _) o

@[simp] theorem self (p : X) : S.branch p p = id :=
  S.branch_def (.id _ _) (S.base p)

theorem local_estimate (p : X) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ z in 𝓝 (0:D.E),
      (S.parts (D.c p z)).Refines (S.parts p) (N (D.c p z)) (S.branch p (D.c p z)) ∧
      ∀ k, ‖S.α p (S.branch p (D.c p z) k) - S.localForm p z k‖ < ε := by
  filter_upwards [(S.strict p).near_refinement (S.inj _) e,(S.strict p).ortho,
    ball_mem_nhds _ (D.pos p)] with t ht ot mt
  obtain ⟨f,r,l⟩ := ht _ _ _ (S.chart_strict mt) (S.full _)
  rw [S.branch_def r ot]
  exact ⟨r,l⟩

theorem refinement (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, (S.parts x).Refines (S.parts p) (N x) (S.branch p x) := by
  let _ := D.top
  dsimp only
  rw [← center D p,eventually_map]
  exact (S.local_estimate p one_pos).mono fun _ h => h.1

theorem onto (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, Function.Surjective (S.branch p x) := by
  let _ := D.top
  exact (S.refinement p).mono fun x h => h.surjective (S.base _) (S.full _)

theorem lower (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, Fintype.card (S.ι p) ≤ Fintype.card (S.ι x) := by
  let _ := D.top
  exact (S.onto p).mono fun x h => Fintype.card_le_of_surjective _ h

theorem compose (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 x, S.branch p y = S.branch p x ∘ S.branch x y := by
  let _ := D.top
  filter_upwards [S.refinement p,(S.ortho p).eventually_nhds] with x hx ox
  have v := hx.near (S.base x) ox.self_of_nhds (S.near x)
  filter_upwards [S.refinement x,v,S.ortho x,ox] with y hy vy oy o
  exact S.branch_def (hy.trans vy oy o) o

end Profile

end Tilt
end SphereIntegrality
end
