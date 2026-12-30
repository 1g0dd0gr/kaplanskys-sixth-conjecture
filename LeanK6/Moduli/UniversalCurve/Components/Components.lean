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

public import LeanK6.Moduli.UniversalCurve.Representability.Homogeneous

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

abbrev Vtx (d : Data m K) := (Data.Field.reconstruct d).Vertex
abbrev Edge (d : Data m K) := (Data.Field.reconstruct d).Node

def axisValue (V : Vtx d) (k : Fin m) := screen d (first V) (second V) k

theorem coordinate_domain (V : Vtx d) : domain d (first V) (second V) = V.val :=
  (fork_domain d (anchors V).ne).unique (anchors V)

theorem domain_eq {i j : Fin m} (h : i ≠ j) :
    domain d i j = (Data.Field.reconstruct d).join i j :=
  (fork_domain d h).join_eq.symm

theorem domain_symm (h : i ≠ j) : domain d i j = domain d j i :=
  (fork_domain d h).symm.unique (fork_domain d h.symm)

theorem zero (V : Vtx d) : axisValue d V (first V) = 0 :=
  (screen_zero d _ _).2

theorem one (V : Vtx d) : axisValue d V (second V) = 1 :=
  (screen_one d (anchors V).ne).2

theorem finite_axis (V : Vtx d) (h : k ∈ V.val) :
    d.Reads (first V) k (second V) (axisValue d V k) :=
  Data.Field.finite d ((coordinate_domain d V).symm ▸ h)

theorem reexpress (V : Vtx d) (h : i ≠ j) (l : V.val ⊆ domain d i j)
    (hk : k ∈ V.val) :
    screen d i j k = screen d i j (first V) +
      (screen d i j (second V) - screen d i j (first V)) * axisValue d V k :=
  (Data.Field.compose d h (anchors V).ne (l (first_mem _)) (l (anchors V).right)
    ((coordinate_domain d V).symm ▸ hk)).2

theorem collapse (V : Vtx d) (h : i ≠ j) (l : V.val ⊂ domain d i j)
    (hk : k ∈ V.val) : screen d i j k = screen d i j (first V) :=
  Data.Field.smaller d h (anchors V).ne ((coordinate_domain d V).symm ▸ l)
    ((coordinate_domain d V).symm ▸ hk)

theorem constant (V W : Vtx d) (l : V.val ⊂ W.val)
    (hi : i ∈ V.val) (hj : j ∈ V.val) : axisValue d W i = axisValue d W j :=
  (collapse d V (anchors W).ne ((coordinate_domain d W).symm ▸ l) hi).trans
    (collapse d V (anchors W).ne ((coordinate_domain d W).symm ▸ l) hj).symm

theorem separated (V : Vtx d) (h : i ≠ j) (e : V.val = domain d i j) :
    screen d i j (first V) ≠ screen d i j (second V) :=
  Data.Field.separate d h (anchors V).ne ((coordinate_domain d V).trans e)

theorem flip (h : i ≠ j) (hk : k ∈ domain d i j) :
    screen d j i k = 1 - screen d i j k :=
  ((Data.Field.finite d hk).flip h).read_eq

theorem above (h : i ≠ j) (g : i ≠ a) :
    domain d i a ⊆ domain d i j ↔ a ∈ domain d i j :=
  ⟨fun l => l (screen_one d g).1,
    fun l => (fork_domain d g).le (fork_domain d h).vertex (screen_zero d i j).1 l⟩

theorem vanishes (h : i ≠ j) (g : i ≠ a) (l : domain d i a ⊂ domain d i j) :
    d.num i a j = 0 := by
  have hi := Data.Field.smaller d h g l (screen_one d g).1
  rw [(screen_zero d i j).2] at hi
  have r := Data.Field.finite d (l.1 (screen_one d g).1)
  rw [hi] at r
  exact Eq.trans r (zero_mul _)

theorem pole (h : i ≠ j) (g : i ≠ a) (l : domain d i a ⊂ domain d i j) :
    d.den i j a = 0 := by
  by_contra ne
  exact l.2 ((above d g h).mpr (mem_filter.mpr ⟨mem_univ _,isUnit_iff_ne_zero.mpr ne⟩))

theorem outside (l : k ∉ domain d i j) :
    d.den i k j = 0 := by
  by_contra ne
  exact l (mem_filter.mpr ⟨mem_univ _,isUnit_iff_ne_zero.mpr ne⟩)

theorem adapted : d.Fits (Data.Field.reconstruct d) := by
  intro i j h k z
  rw [← domain_eq d h] at z
  exact (Data.Field.finite d z).unit

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
