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

public import LeanK6.LinkInvariants.HeightIntervals.Heights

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

def compose (x y z : Vertex C n → ℝ) (c : C) (k : Fin n) : E3 :=
  WithLp.toLp 2 ![x (c,k),y (c,k),z (c,k)]

omit [NeZero n] in
theorem compose_self (B : C → Fin n → E3) :
    compose (xCoord B) (yCoord B) (zCoord B) = B := by
  funext c k
  ext r
  fin_cases r <;> rfl

omit [NeZero n] in
theorem tendsto_compose {I : Type*} {l : Filter I}
    {X Y Z : I → Vertex C n → ℝ} {x y z : Vertex C n → ℝ}
    (f : Tendsto X l (𝓝 x)) (g : Tendsto Y l (𝓝 y)) (h : Tendsto Z l (𝓝 z)) :
    Tendsto (fun b => compose (X b) (Y b) (Z b)) l (𝓝 (compose x y z)) := by
  refine tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mpr fun k => ?_
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun r => ?_
  fin_cases r
  · exact tends_coord f (c,k)
  · exact tends_coord g (c,k)
  exact tends_coord h (c,k)

variable {p q r : MeshState C n} {s : Set (MeshState C n)} {d : FramedLink D}

theorem middle_tie (hr : Regular (yCoord q.1) (yCoord p.1)) (h : r ∈ segment ℝ p q)
    (i : Vertex C n) (e : above r i = 0) (hn : 3 ≤ n) :
    SingleTie (yCoord r.1) i (cycle C n i) := by
  obtain ⟨a,b,_,_,ab,rfl⟩ := h
  apply linear_tie hr _ ab _ ((cycle_noShort C hn).step i) (sub_eq_zero.mp e).symm
  intro k
  simp [yCoord]

variable [Finite C]

def WallCondition (C : Type*) (n : ℕ) [NeZero n] [Finite C] (col : C → D) : Prop :=
  ∀ p : MeshState C n, Admissible p → ∀ i, SingleTie (yCoord p.1) i (cycle C n i) → Determined p col

theorem wall_segment (w : WallCondition C n col) (hs : Convex ℝ s)
    (ha : ∀ t ∈ s, Admissible t) (hp : p ∈ s) (hq : q ∈ s)
    (hr : Regular (yCoord q.1) (yCoord p.1)) (e : Reads p col d) : Reads q col d := by
  apply propagate (convex_segment p q (𝕜:=ℝ)).isPreconnected (left_mem_segment ..)
    (right_mem_segment ..) (ha p hp).count _ e
  intro r m
  have a := ha r (hs.segment_subset hp hq m)
  by_cases h : Tilted r
  · exact determined a h.edges col
  unfold Tilted at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact w r a _ (middle_tie hr m i hi a.count)

omit [NeZero n] in
theorem intermediate (hp : Function.Injective (yCoord p.1)) (hq : Function.Injective (yCoord q.1))
    (h : s ∈ 𝓝 r) :
    ∃ t ∈ s, Regular (yCoord t.1) (yCoord p.1) ∧ Regular (yCoord t.1) (yCoord q.1) := by
  let f := fun x => (compose (xCoord r.1) x (zCoord r.1), r.2)
  have t : Tendsto f (𝓝 (yCoord r.1)) (𝓝 r) := by
    have k := tendsto_compose (x:=xCoord r.1) (z:=zCoord r.1) tendsto_const_nhds
      (tendsto_id : Tendsto id (𝓝 (yCoord r.1)) (𝓝 (yCoord r.1))) tendsto_const_nhds
    rw [compose_self] at k
    exact k.prodMk_nhds tendsto_const_nhds
  have d := (dense_regular_y hp).inter_of_isOpen_left (dense_regular_y hq) (open_regular_y _)
  obtain ⟨x,hx,h₁,h₂⟩ := mem_closure_iff_nhds.mp (d (yCoord r.1)) _ (t h)
  exact ⟨f x,hx,h₁,h₂⟩

theorem determined_of_wall (w : WallCondition C n col) (a : Admissible p) :
    Determined p col := by
  obtain ⟨s,op,cv,hp,ha⟩ := cell a
  obtain ⟨q,hq,u⟩ := regular_near (eventually_mem_set.mpr (op.mem_nhds hp))
  obtain ⟨d,g⟩ := determined (ha q hq).1 (regular_tilted u a.count).edges col
  refine ⟨d,?_⟩
  filter_upwards [op.mem_nhds hp] with r hr reg hn
  obtain ⟨e,g'⟩ := determined (ha r hr).1 (regular_tilted reg hn).edges col
  obtain ⟨z,hz,t,t'⟩ := intermediate u.inj reg.inj (op.mem_nhds hp)
  have x := wall_segment w cv (fun _ h => (ha _ h).1) hq hz t g
  have y := wall_segment w cv (fun _ h => (ha _ h).1) hr hz t' g'
  exact (g'.eq reg hn).trans (y.unique x hn)

end LeanK6.Divisibility.Slabs
end

