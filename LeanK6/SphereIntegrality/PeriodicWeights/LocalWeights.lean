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
public import LeanK6.SphereIntegrality.NormDeformations.Relate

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

structure Weight (S : Profile D ρ N) (P : ℝ) where
  pos : 0 < P
  r : ∀ p, S.ι p → X → ℝ
  d : ∀ p, S.ι p → Covec D.E
  deriv : ∀ p i, HasStrictFDerivAt (r p i ∘ D.c p) (d p i) 0
  localize : let _ := D.top
             ∀ p, ∀ᶠ x in 𝓝 p, ∀ i, Cong P (r p (S.branch p x i) x) (r x i x)
  act : ∀ g x i, Cong P (r (g • x) (S.perm g x i) (g • x)) (r x i x)

namespace Weight
open Chart
variable {S : Profile D ρ N} {P : ℝ} (T : Weight S P) {x p : X} {z : D.E}

def model (p : X) : Model X K W n where
  N := N
  ι := S.ι p
  D := S.parts p
  w i y := phase P (T.r p i y)

theorem cont (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i, ContinuousAt (T.r p i) y := by
  let _ := D.top
  dsimp only
  apply eventually_all.mpr
  intro i
  rw [← center D p,eventually_map]
  obtain ⟨U,u,b⟩ := square_nhds (strict_lip (T.deriv p i))
  filter_upwards [ball_mem_nhds _ (D.pos p),eventually_eventually_nhds.mpr u] with z h k
  rw [ContinuousAt,← D.nhds_chart p h,tendsto_map'_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have c : Continuous (fun y => (‖T.d p i‖+1)*‖y-z‖) := by fun_prop
  filter_upwards [k,(c.tendsto z).eventually (gt_mem_nhds (by simpa using e))] with y y₁ y₂
  rw [dist_eq_norm]
  exact (b _ y₁ _ (mem_of_mem_nhds k)).trans_lt y₂

theorem regular (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, (T.model p).Regular y := by
  let _ := D.top
  filter_upwards [(S.ortho p).eventually_nhds,T.cont p] with y hy cy
  exact ⟨S.near y,hy,fun i => (phase_cont P).continuousAt.comp (cy i)⟩

theorem phase_at (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, ∀ i, (T.model p).w (S.branch p x i) x = (T.model x).w i x := by
  let _ := D.top
  exact (T.localize p).mono fun _ h i => (h i).phase_eq T.pos

theorem similar (p : X) :
    let _ := D.top
    ∀ᶠ x in 𝓝 p, (T.model x).Similar (T.model p) x := by
  let _ := D.top
  filter_upwards [S.refinement p,T.regular p,(T.phase_at p).eventually_nhds,S.compose p] with x b g k c
  apply Model.similar_of_refines (M := T.model x) (T := T.model p) (LinearEquiv.refl K W) (.of_forall fun _ => rfl)
    (S.ortho x) g (S.branch p x) (Pieces.refines_refl_move b)
  filter_upwards [k,c,T.phase_at x,S.onto x] with y ky cy my oy i
  obtain ⟨j,rfl⟩ := oy i
  have r := ky j
  rw [cy,Function.comp_apply] at r
  exact (my j).trans r.symm

theorem translate (g : Γ) (p : X) :
    let _ := D.top
    ((T.model (g • p)).pull (fun y => g • y)).Similar (T.model p) p := by
  let _ := D.top
  have c := (D.smul_cont g).tendsto p
  apply Model.Similar.symm
  apply Model.similar_of_refines (linear ρ g)
    (.of_forall fun y => (push_base S.act g y).symm) (S.ortho p)
    (((T.regular (g • p)).self_of_nhds).pull (D.smul_cont g).continuousAt)
    (S.perm g p) (S.perm_refines _ _)
  filter_upwards [S.perm_branch g p,S.onto p,T.phase_at p,c.eventually (T.phase_at (g • p))]
    with x hx ox m k i
  obtain ⟨j,rfl⟩ := ox i
  have r := k (S.perm g x j)
  rw [hx j] at r
  exact (m j).trans (((T.act g x j).phase_eq T.pos).symm.trans r.symm)

theorem compose_deriv (h : z ∈ ball 0 (D.r p)) (i : S.ι (D.c p z)) :
    HasStrictFDerivAt (T.r (D.c p z) i ∘ D.c p)
      ((T.d (D.c p z) i).comp (atPoint D p z)) z := by
  have := S.plain
  have a := change_smooth (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) h
    (by rw [D.centre,one_smul])
  let f := Chart.change D (D.c p z) 1 p
  have b : HasStrictFDerivAt (T.r (D.c p z) i ∘ D.c (D.c p z)) (T.d (D.c p z) i) (f z) := by
    rw [show f z = 0 from shift_zero _ _ _]; exact T.deriv _ _
  have e : (T.r (D.c p z) i ∘ D.c p) =ᶠ[𝓝 z]
      (fun y => (T.r (D.c p z) i ∘ D.c (D.c p z)) (f y)) := by
    filter_upwards [a] with y hy
    simp only [f,Function.comp_apply,← hy.2.2,one_smul]
  exact (b.comp z (at_point h).2).congr_of_eventuallyEq e.symm

def localJet (h : z ∈ ball 0 (D.r p)) : ((T.model (D.c p z)).pull (D.c p)).Jet z P where
  α := S.localForm p z
  g i := (T.d (D.c p z) i).comp (atPoint D p z)
  r i := T.r (D.c p z) i ∘ D.c p
  strict := S.chart_strict h
  deriv := T.compose_deriv h
  lift := .of_forall fun _ _ => rfl

def centerJet (p : X) : ((T.model p).pull (D.c p)).Jet 0 P where
  α := S.α p
  g := T.d p
  r i := T.r p i ∘ D.c p
  strict := S.strict _
  deriv := T.deriv p
  lift := .of_forall fun _ _ => rfl

end Weight

end Tilt
end SphereIntegrality
end
