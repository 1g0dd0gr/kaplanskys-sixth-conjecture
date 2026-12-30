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

public import LeanK6.LinkInvariants.AngularCoordinates.Sampling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

variable [NeZero n] {v : Component g → Fin n → E3} {p q : Vertex (Component g) n}

def Towards (v : Component g → Fin n → E3) (p q : Vertex (Component g) n) (x : E3) :=
  ∃ u : ℝ, 0 < u ∧ x = blend (node v p) (node v q) u

omit [NeZero n] in
theorem Towards.lt {x : E3} (h : Towards v p q x) {k : Fin 3}
    (a : node v p k < x k) : node v p k < node v q k := by
  obtain ⟨u,hu,rfl⟩ := h
  simp only [blend, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at a
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [a]

omit [NeZero n] in
theorem Towards.gt {x : E3} (h : Towards v p q x) {k : Fin 3}
    (a : x k < node v p k) : node v q k < node v p k := by
  obtain ⟨u,hu,rfl⟩ := h
  simp only [blend, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at a
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [a]

theorem outgoing (v : Component g → Fin n → E3) (c : Component g) (z : ℤ) :
    ∀ᶠ t in 𝓝[>] (grid n z),
      Towards v (c,vertexIndex n z) (cycle (Component g) n (c,vertexIndex n z)) (polygonFin (v c) t) := by
  have rg := grid_strict (NeZero.pos n) (show z < z+1 by omega)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rg)] with t ht hu
  have w : t ∈ Icc (grid n z) (grid n (z+1)) := ⟨le_of_lt ht,le_of_lt hu⟩
  have a := (div_lt_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n))).mp ht
  rw [polygonFin,polygon_eq _ (NeZero.pos n) w]
  refine ⟨n*t-z,by linarith,?_⟩
  simp only [repeatVertices,index_succ,cycle_apply,node]

theorem incoming (v : Component g → Fin n → E3) (c : Component g) (z : ℤ) :
    ∀ᶠ t in 𝓝[<] (grid n z),
      Towards v (c,vertexIndex n z) ((cycle (Component g) n).symm (c,vertexIndex n z)) (polygonFin (v c) t) := by
  have rg := grid_strict (NeZero.pos n) (show z-1 < z by omega)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds rg)] with t ht hu
  have w : t ∈ Icc (grid n (z-1)) (grid n (z-1+1)) := ⟨le_of_lt hu,by rw [sub_add_cancel]; exact le_of_lt ht⟩
  have a := (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n))).mp ht
  have prev : (cycle (Component g) n).symm (c,vertexIndex n z) = (c,vertexIndex n (z-1)) := by
    rw [Equiv.symm_apply_eq,cycle_apply,← index_succ,sub_add_cancel]
  rw [polygonFin,polygon_eq _ (NeZero.pos n) w,prev]
  refine ⟨1-(n*t-↑(z-1 : ℤ)),by push_cast; linarith,?_⟩
  simp only [repeatVertices,sub_add_cancel,node,blend,sub_sub_cancel]
  rw [add_comm]

end LeanK6.Divisibility.Angular
end

