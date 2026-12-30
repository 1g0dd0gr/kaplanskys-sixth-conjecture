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

public import LeanK6.LinkInvariants.HeightIntervals.Pairs
public import LeanK6.LinkInvariants.HeightIntervals.Compare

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

theorem move_corrections (a : Admissible p) (r : xyRegular p.1) (col : C → D)
    (K : Vertex C n → ℤ) (m : ∀ c, ∑ j, K (c,j) = countTurns p.1 p.2 c) :
    Isotopic (raw p r a.count col)
      (correctedDiagram r (cycle_noShort C a.count) (zCoord p.1) (along_cycle n col) K) := by
  have f := centered a.count (regular_tilted r a.count).edges a.embedded
  have e := eventually_isotopic (l₀:=𝓝 p) f
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (along_cycle n col)
  apply e.self_of_nhds r r (offsets n (countTurns p.1 p.2)) K
  apply allocate a.count
  intro c
  simp [m,offsets_sum,shift]

omit [Finite C] in
theorem place_away (hn : 3 ≤ n) (i : Vertex C n) (w : C → ℤ) :
    ∃ K : Vertex C n → ℤ, K i = 0 ∧ K (cycle C n i) = 0 ∧ ∀ c, ∑ j, K (c,j) = w c := by
  let k := ((cycle C n).symm i).2
  let K : Vertex C n → ℤ := fun j => if j.2 = k then w j.1 else 0
  have s := cycle_noShort C hn
  have u : i.2 ≠ k := fun g => s.pred i (Prod.ext rfl g.symm)
  have v : (cycle C n i).2 ≠ k := fun g => pred_ne_succ s i (Prod.ext rfl g.symm)
  exact ⟨K,by simp [K,u],by simp [K,v],fun c => by simp [K]⟩

theorem swap_decision (p : MeshState C n) (a : Admissible p) (i : Vertex C n)
    (h : ClearLane (cycle C n) (xCoord p.1) (yCoord p.1) i) (col : C → D) :
    Determined p col := by
  have s := h.short
  have g := (swapMesh_cont (i:=i) a.count (fun _ => h.tie.ne s)).tendsto
  rw [swapMesh_fixed a.count h.tie] at g
  have j : Tendsto id (𝓝 p) (𝓝 p) := tendsto_id
  apply at_lane a h
  filter_upwards [a.eventually,g.eventually a.eventually,
    eventually_nearLane h (coord_tendsto j 0) (coord_tendsto j 1),
    eventually_nearLane h (coord_tendsto g 0) (coord_tendsto g 1)]
    with q b b' u u' r r' pos eq
  obtain ⟨K,ki,kj,m⟩ := place_away a.count i (countTurns q.1 q.2)
  have d := move_corrections b r col K m
  have d' := move_corrections b' r' col K (by rwa [← eq])
  obtain ⟨es,T,P⟩ := corrected_draws r s (zCoord q.1) (along_cycle n col) K
  obtain ⟨fs,U,Q⟩ := corrected_draws r' s (zCoord (swapMesh i q).1) (along_cycle n col) K
  have e : Paired (cycle C n) i (xCoord q.1) (yCoord q.1) (zCoord q.1)
      (xCoord (swapMesh i q).1) (yCoord (swapMesh i q).1) (zCoord (swapMesh i q).1) :=
    Paired.of_glide s r r' _
  have m := pass_wall (u r) (u' r') e (sub_pos.mp pos) T U (along_cycle n col) ki kj
  exact Quot.sound (d.trans ((Layering.iso_of_translate
    (m (.twisted P) (.twisted Q)).eq).trans d'.symm))

theorem all_determined (a : Admissible p) (col : C → D) : Determined p col :=
  determined_of_wall (wall_of_clear fun p h i u => swap_decision p h i u col) a

theorem connected_read {s : Set (MeshState C n)} (hs : IsPreconnected s) (hp : p ∈ s)
    (hq : q ∈ s) (ha : ∀ p ∈ s, Admissible p) {d : FramedLink D} (u : Reads p col d) :
    Reads q col d :=
  propagate hs hp hq (ha p hp).count (fun _ h => all_determined (ha _ h) col) u

theorem invariant {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    {P : I → MeshState C n} (c : Continuous P) (h : ∀ i, Admissible (P i))
    (col : C → D) : ∃ d, ∀ i, Reads (P i) col d := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨Quot.mk Isotopic (.wires _),fun i => isEmptyElim i⟩
  | inr e =>
    obtain ⟨i⟩ := e
    obtain ⟨d,u⟩ := all_determined (h i) col
    exact ⟨d,fun j => connected_read (isPreconnected_range c) (mem_range_self i)
      (mem_range_self j) (by rintro _ ⟨k,rfl⟩; exact h k) u⟩

end LeanK6.Divisibility.Slabs
end

