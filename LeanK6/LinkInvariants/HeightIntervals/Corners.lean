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

public import LeanK6.LinkInvariants.HeightIntervals.Lane

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable [Finite C] {p q : MeshState C n}

theorem wall_of_clear
    (h : ∀ p : MeshState C n, Admissible p → ∀ i,
      ClearLane (cycle C n) (xCoord p.1) (yCoord p.1) i → Determined p col) :
    WallCondition C n col := by
  apply wall_of_collapsed
  intro p a i tie e
  apply extend_decision _ a
  intro S m
  let f := fun x => (compose x (yCoord p.1) (zCoord p.1),p.2)
  have t : Tendsto f (𝓝 (xCoord p.1)) (𝓝 p) := by
    have g := tendsto_compose (y:=yCoord p.1) (z:=zCoord p.1)
      (tendsto_id : Tendsto id (𝓝 (xCoord p.1)) (𝓝 (xCoord p.1))) tendsto_const_nhds tendsto_const_nhds
    rw [compose_self] at g
    exact g.prodMk_nhds tendsto_const_nhds
  obtain ⟨x,⟨u,b⟩,l⟩ := clear_near (cycle_noShort C a.count) tie e
    (S:=f ⁻¹' (S ∩ {p | Admissible p})) (t (inter_mem m a.eventually))
  exact ⟨f x,u,fun _ w => w,h (f x) b i l⟩

omit [Finite C] in
theorem ClearLane.projected (h : ClearLane (cycle C n) (xCoord B) (yCoord B) i)
    (c : C) : ProjectedRegular (B c) :=
  fun k => h.bent (c,k)

theorem eventually_projected (h : ∀ c, ProjectedRegular (p.1 c)) :
    ∀ᶠ q in 𝓝 p, ∀ c, ProjectedRegular (q.1 c) := by
  apply eventually_all.mpr
  intro c
  apply eventually_all.mpr
  intro k
  have g : Continuous (fun q : MeshState C n => detXY
      (edgeVector (q.1 c) k) (edgeVector (q.1 c) (k+1))) := by
    unfold detXY edgeVector
    fun_prop
  exact (g.tendsto _).eventually (eventually_ne_nhds (h c k))

theorem eventually_direction (h : ∀ c, RegularDirection (roundedDirection (p.1 c))) :
    ∀ᶠ q in 𝓝 p, ∀ c, RegularDirection (roundedDirection (q.1 c)) := by
  apply eventually_all.mpr
  intro c
  let P (q : MeshState C n) (t : ℝ) := Nonvertical (roundedDirection (q.1 c) t)
  have k : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, P q t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have f : Continuous (fun q : MeshState C n => q.1 c) := by fun_prop
    have g := continuous_xySq.comp (FramingMotion.continuous_direction f)
    exact (g.tendsto (p,t)).eventually (lt_mem_nhds ((h c).nonvertical t))
  filter_upwards [k] with q hq
  refine ⟨continuous_roundedDirection _,periodic_roundedDirection _,fun t => ?_⟩
  rw [← periodic_fract (periodic_roundedDirection _)]
  exact hq _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

omit [Finite C] in
theorem motion_turns {I : unitInterval → MeshState C n}
    (h : Continuous I) (u : ∀ t, Transverse (I t)) (b : ∀ t c, RegularDirection (roundedDirection ((I t).1 c)))
    (s t : unitInterval) : countTurns (I s).1 (I s).2 = countTurns (I t).1 (I t).2 := by
  funext c
  exact correction_invariant
    (continuous_direction ((continuous_apply c).comp h.fst))
    (continuous_field ((continuous_apply c).comp h.snd))
    (fun _ => periodic_roundedDirection _) (fun _ => periodic_roundedField _)
    (fun z => (b z c).nonvertical) (fun z => u z c) s t

theorem stable_direction_turns (a : Admissible p) (h : ∀ c, RegularDirection (roundedDirection (p.1 c))) :
    ∀ᶠ q in 𝓝 p, countTurns q.1 q.2 = countTurns p.1 p.2 := by
  let := Fintype.ofFinite C
  obtain ⟨δ,hδ,j⟩ := Metric.mem_nhds_iff.mp (a.eventually.and (eventually_direction h))
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  let I : unitInterval → MeshState C n := fun u => (1 - u.val) • q + u.val • p
  have f (u : unitInterval) : Admissible (I u) ∧ ∀ c, RegularDirection (roundedDirection ((I u).1 c)) :=
    j (convex_ball p δ hq (Metric.mem_ball_self hδ) (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel ..))
  have m := motion_turns (I:=I) (by unfold I; fun_prop) (fun t => (f t).1.framed) (fun t => (f t).2) 0 1
  simpa [I] using m


theorem stable_turns (a : Admissible p) (h : ∀ c, ProjectedRegular (p.1 c)) :
    ∀ᶠ q in 𝓝 p, countTurns q.1 q.2 = countTurns p.1 p.2 :=
  stable_direction_turns a (fun c => (h c).direction)

end LeanK6.Divisibility.Slabs
end

