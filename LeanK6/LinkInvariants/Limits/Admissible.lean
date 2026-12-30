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

public import LeanK6.LinkInvariants.Limits.Embedding
public import LeanK6.LinkInvariants.Limits.Velocity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable {N : I → ℕ} [∀ i, NeZero (N i)] {p : (i : I) → MeshState C (N i)}
    {f g : C → ℝ → E3} {L : C → ℝ → Test}

abbrev polylines (v : C → Fin n → E3) := fun c => polygonFin (v c)

theorem transverse_near
    (h : Approaches l (fun i => polylines (p i).1) (fun i => polylines (p i).2) f g L)
    (hn : Tendsto N l atTop) (c : C) (t : ℝ) :
    ∀ᶠ y : I × ℝ in l ×ˢ 𝓝 t, LinearIndependent ℝ
      ![roundedDirection ((p y.1).1 c) y.2,roundedField ((p y.1).2 c) y.2] := by
  obtain ⟨a,b,ht,e⟩ := h.chart c t
  have v := isOpen_Ioo.eventually_mem ht
  have n : Tendsto (fun y : I × ℝ => N y.1) (l ×ˢ 𝓝 t) atTop := hn.comp tendsto_fst
  have m : Tendsto (@Prod.snd I ℝ) (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have w := (h.field c).along tendsto_fst (tendsto_pause n m)
  filter_upwards [(tendsto_fst.prodMk w).eventually e,(tendsto_grid_prev n m).eventually v,
    (tendsto_grid_cell n m).eventually v,(tendsto_grid_succ_cell n m).eventually v]
    with y chk u d r
  rw [roundedField_pause]
  exact test_independent chk.2.1 chk.1 (direction_pos _ chk.2.2 u d r)

theorem admissible [Finite C]
    (h : Approaches l (fun i => polylines (p i).1) (fun i => polylines (p i).2) f g L)
    (hn : Tendsto N l atTop) (e : Embedded f) : ∀ᶠ i in l, Admissible (p i) := by
  have w : ∀ᶠ i in l, Transverse (p i) := by
    refine eventually_all.mpr fun c => ?_
    let P (i : I) (t : ℝ) := LinearIndependent ℝ
      ![roundedDirection ((p i).1 c) t,roundedField ((p i).2 c) t]
    have z : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, P i t :=
      compact_uniform isCompact_Icc fun t _ => transverse_near (p:=p) h hn c t
    filter_upwards [z] with i d t
    have j := d (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    unfold P at j
    rwa [periodic_fract (periodic_roundedDirection _), periodic_fract (periodic_roundedField _)] at j
  filter_upwards [hn.eventually (eventually_ge_atTop 3),
    h.embedded e (fun _ _ => periodic_polygonFin _),w] with i u d r
  exact ⟨u,d,r⟩

end LeanK6.Divisibility.LinkLimit
end

