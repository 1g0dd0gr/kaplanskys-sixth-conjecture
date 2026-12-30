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
public import LeanK6.SphereIntegrality.ComplexAnalysis.ArcLift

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
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {x : E} {a b : E → ℂ} {P : E → Prop}


def cell (s : Finset (E → ℂ)) (b : E → ℂ) (y : E) := b y ≠ 0 ∧ ∀ g ∈ s, g y = 0

def ArcProperty (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  ∀ (P : E → Prop) (x : E), Decided P x → (∃ᶠ y in 𝓝[≠] x, P y) → Arc P x

theorem Decided.cell {s : Finset (E → ℂ)} (h : ∀ g ∈ s, Hol g x) (k : Hol b x) :
    Decided (cell s b) x := by
  refine ⟨insert b s,by simpa using And.intro k h,_,univ_mem,fun y _ z _ e => ?_⟩
  apply propext
  exact and_congr (not_congr (e b (Finset.mem_insert_self _ _)))
    (forall_congr' fun g => forall_congr' fun m => e _ (Finset.mem_insert_of_mem m))

variable {f B : E × ℂ → ℂ} {s : Finset (E × ℂ → ℂ)} {R : ℝ}

theorem small_tube {P : ℂ → Prop} (h : Hol f 0) (p : ∀ᶠ z in 𝓝 (0:ℂ), P z)
    (q : ∀ᶠ z in 𝓝[≠] (0:ℂ), f (0,z) ≠ 0) :
    ∃ R, Tube f 0 0 R ∧ (∀ w ∈ closedBall (0:ℂ) R, f (0,w) = 0 → w = 0) ∧
      ∀ w ∈ closedBall (0:ℂ) R, P w := by
  have j : Tendsto (fun z : ℂ => ((0:E),z)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨R,t,u⟩ := nhds_basis_closedBall.mem_iff.mp
    ((p.and (j.eventually h.near)).and (eventually_nhdsWithin_iff.mp q))
  have r (w) (m : w ∈ closedBall (0:ℂ) R) (e : f (0,w) = 0) : w = 0 :=
    by_contra fun n => (u m).2 n e
  refine ⟨R,⟨t,fun _ m => (u m).1.2,?_⟩,r,fun _ m => (u m).1.1⟩
  intro w m e
  have d := mem_sphere.mp m
  rw [r w (sphere_subset_closedBall m) e,dist_self] at d
  exact t.ne d

omit [NormedSpace ℂ E] in
theorem projected_freq (m : f ∈ s) (h : ∃ᶠ y in 𝓝[≠] (0:E × ℂ), cell s B y)
    (t : 0 < R) (u : ∀ w ∈ closedBall (0:ℂ) R, f (0,w) = 0 → w = 0) :
    ∃ᶠ y in 𝓝[≠] (0:E), projected f B 0 R s y := by
  apply freq_ne.mpr
  have k : Tendsto (Prod.snd : E × ℂ → ℂ) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  apply (show Tendsto (Prod.fst : E × ℂ → E) (𝓝 0) (𝓝 0) from continuous_fst.tendsto _).frequently
  refine ((freq_ne.mp h).and_eventually (k.eventually
    (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ closedBall 0 R from closedBall_mem_nhds _ t))).mono ?_
  rintro ⟨y,w⟩ ⟨⟨a,b⟩,c⟩
  have e := b.2 _ m
  refine ⟨?_,w,c,e,b⟩
  change y ≠ 0
  rintro rfl
  exact a (Prod.ext rfl (u w c e))

theorem arc_project [FiniteDimensional ℂ E] (k : ArcProperty E)
    (p : ∀ g ∈ s, Hol g 0) (l : Hol B 0) (m : f ∈ s)
    (h : ∃ᶠ y in 𝓝[≠] (0:E × ℂ), cell s B y)
    (q : ∀ᶠ z in 𝓝[≠] (0:ℂ), f (0,z) ≠ 0) : Arc (cell s B) 0 := by
  have j : Tendsto (fun z : ℂ => ((0:E),z)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨R,a,b,c⟩ := small_tube (p _ m) (P := fun z => Hol B (0,z) ∧ ∀ g ∈ s, Hol g (0,z))
    ((j.eventually l.near).and ((eventually_all_finset s).mpr fun _ r => j.eventually (p _ r).near)) q
  exact a.lift b (Decided.cell p l)
    (k _ _ (projection a (fun _ r => (c _ r).1) (fun _ t _ r => (c _ r).2 _ t))
      (projected_freq m h a.pos b))

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
