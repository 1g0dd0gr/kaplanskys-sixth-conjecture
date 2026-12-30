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

public import LeanK6.Moduli.RootStacks.Fibers.Coordinate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data.Reads

variable {d : Data m R}

theorem compose (h : i ≠ j) (g : a ≠ b) (ha : d.Reads i a j u)
    (hb : d.Reads i b j v) (hk : d.Reads a k b w) :
    d.Reads i k j (u + (v-u)*w) :=
  (Moving.marked d (some k)).affine h g ha hb hk

theorem rebase_unit (h : i ≠ j) (g : a ≠ b) (ha : d.Reads i a j u)
    (hb : d.Reads i b j v) (hk : d.Reads i k j w) {z : R} (e : z * (v-u) = 1) (hu : IsUnit u) :
    d.Reads a k b (z * (w-u)) := by
  rcases subsingleton_or_nontrivial R with l|l
  · exact Subsingleton.elim _ _
  have f : i ≠ a := by
    rintro rfl
    exact hu.ne_zero (ha.unique (zero d i j))
  let t := (↑hu.unit⁻¹ : R)
  have ht : t * u = 1 := hu.val_inv_mul
  have r := (ha.div hb h f ht).flip f
  have s := (ha.div hk h f ht).flip f
  have inv : (-z*u) * (1 - t*v) = 1 := by linear_combination z*v*ht + e
  have l := r.div s f.symm g inv
  rw [show -z*u * (1 - t*w) = z * (w-u) by linear_combination z*w*ht] at l
  exact l

theorem rebase (h : i ≠ j) (g : a ≠ b) (ha : d.Reads i a j u)
    (hb : d.Reads i b j v) (hk : d.Reads i k j w) {z : R} (e : z * (v-u) = 1) :
    d.Reads a k b (z * (w-u)) := by
  apply separate u
  intro A _ f l
  have ef : f z * (f v - f u) = 1 := by rw [← map_sub,← map_mul,e,map_one]
  rw [map_mul,map_mul,map_sub]
  rcases l with s|s
  · exact rebase_unit h g (ha.push f) (hb.push f) (hk.push f) ef s
  have e' : -f z * ((1-f v) - (1-f u)) = 1 := by linear_combination ef
  have r := rebase_unit h.symm g ((ha.push f).flip h) ((hb.push f).flip h)
    ((hk.push f).flip h) e' s
  rw [show -f z * ((1-f w) - (1-f u)) = f z * (f w - f u) by ring] at r
  exact r

end Data.Reads

end LeanK6.Divisibility.RootAlgebra.Ratios
end
