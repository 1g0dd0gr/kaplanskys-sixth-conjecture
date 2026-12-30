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

public import LeanK6.LinkInvariants.DiagramRefinement.Amount

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

variable {B : Type*} [Finite B] [Finite C] {D : Type} {d : FramedLink D}
    {p : MeshState C n} {q : MeshState B m}
    {π : Vertex B m → Vertex C n} {col : C → D} {col' : B → D}

theorem Finer.reads (g : Finer (cycle C n) (xCoord p.1) (yCoord p.1) (zCoord p.1)
    (cycle B m) (xCoord q.1) (yCoord q.1) (zCoord q.1) π)
    (a : Admissible p) (b : Admissible q) (r : xyRegular p.1) (f : Directed q)
    (o : along n col ∘ π = along m col')
    (h : ∀ c, ∑ i, credit (cycle B m) (yCoord q.1) π (offsets n (countTurns p.1 p.2)) (c,i) =
      countTurns q.1 q.2 c) : Reads q col' (read p r a.count col) := by
  have l : Tendsto id (𝓝 q) (𝓝 q) := tendsto_id
  have z : ∀ j, (along n col ∘ π) (cycle B m j) = (along n col ∘ π) j := by
    rw [o]
    exact along_cycle m col'
  have t := g.eventually_draw r (coord_tendsto l 0) (coord_tendsto l 1) (coord_tendsto l 2)
    (along_cycle n col) z (offsets n (countTurns p.1 p.2))
  filter_upwards [b.eventually,stable_direction_turns b f,t] with w w₀ w₁ w₂ r' hn
  have u := w₂ r'
  have E (c : Vertex B m → D) (g : ∀ j, c (cycle B m j) = c j) (e : c = along m col')
      (K : Vertex B m → ℤ) :
      correctedDiagram r' (cycle_noShort B hn) (zCoord w.1) g K =
        correctedDiagram r' (cycle_noShort B hn) (zCoord w.1) (along_cycle m col') K := by
    subst c
    rfl
  change Isotopic _ (correctedDiagram r' (cycle_noShort B hn) (zCoord w.1) z _) at u
  rw [E _ z o] at u
  exact Quot.sound ((move_corrections w₀ r' col'
    (credit (cycle B m) (yCoord q.1) π (offsets n (countTurns p.1 p.2))) (by rwa [w₁])).trans u.symm)

theorem divide_read (a : Admissible p) (r : xyRegular p.1) (col : C → D) (m : ℕ) [NeZero m] :
    Reads (subdivide m p) col (read p r a.count col) := by
  have h : Directed p := fun c => (r.projected a.count c).direction
  have g := divide_finer a r m
  apply g.reads a (divide_ok a m) r (divide_directed h m) rfl
  intro c
  rw [sum_credit a.count g.orient,FramingMotion.offsets_sum,divide_turns h a]

omit [Finite C] in
theorem continuous_divide [NormedAddCommGroup E] [NormedSpace ℝ E] (n m : ℕ)
    [NeZero n] [NeZero m] : Continuous (fun v : Fin n → E => divide v m) := by
  apply continuous_pi
  apply joint_all
  intro k j
  simp only [divide_joint]
  unfold blend
  fun_prop

omit [Finite C] in
theorem continuous_subdivide (m : ℕ) [NeZero m] :
    Continuous (subdivide m (C:=C) (n:=n)) := by
  have g : Continuous (fun p : C → Fin n → E3 => fun c => divide (p c) m) :=
    continuous_pi fun c => (continuous_divide n m).comp (continuous_apply c)
  exact (g.comp continuous_fst).prodMk (g.comp continuous_snd)

theorem divide_reads (a : Admissible p) (h : Reads p col d) (m : ℕ) [NeZero m] :
    Reads (subdivide m p) col d := by
  obtain ⟨d',u⟩ := all_determined (divide_ok a m) col
  obtain ⟨q,⟨⟨g,v⟩,w⟩,r⟩ := regular_near ((a.eventually.and h.near).and
    (((continuous_subdivide m).tendsto p).eventually u.near))
  have e := w.unique (divide_read g r col m) (divide_ok g m).count
  rwa [← (e.trans (v.eq r g.count))]

end LeanK6.Divisibility.Refinement
end

