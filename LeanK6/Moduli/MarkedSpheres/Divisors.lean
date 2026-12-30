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

public import LeanK6.Moduli.MarkedSpheres.Branches

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

abbrev Cut (m : ℕ) := {S : Cluster m // S ≠ univ ∧ 2 ≤ S.card}

def Tree.cut {C : Tree m} (S : C.Node) : Cut m :=
  ⟨S.val.val,S.property,by
    obtain ⟨i,j,f⟩ := C.at_vertex S.val.property
    exact one_lt_card.mpr ⟨i,f.left,j,f.right,f.ne⟩⟩

namespace Cut

variable (S : Cut m) (C D : Tree m)

def strand (S : Cut m) {C : Tree m} (h : S.val ∈ C.vertices) : C.Node := ⟨⟨_,h⟩,S.property.1⟩

def parameter (q : Curves m) : ℂ :=
  if h : S.val ∈ C.vertices then (Tree.axis (strand S h)).normal q else 1

def transition (q : Curves m) : ℂ :=
  if h : S.val ∈ C.vertices then
    if g : S.val ∈ D.vertices then
      (Tree.axis (strand S h)).change (Tree.axis (strand S g)) q
    else S.parameter D q / S.parameter C q
  else S.parameter D q / S.parameter C q

def factor (z : Gauge m r) : Phase r :=
  if h : S.val ∈ C.vertices then (Tree.axis (strand S h)).multiplier z else 1

variable [NeZero r]

def sectionRoot (x : Stable m r) : ℂ :=
  if h : S.val ∈ C.vertices then (Tree.axis (strand S h)).parameter x else 1

def transitionRoot (x : Stable m r) : ℂ :=
  if h : S.val ∈ C.vertices then
    if g : S.val ∈ D.vertices then
      (Tree.axis (strand S h)).changeRoot (Tree.axis (strand S g)) x
    else S.sectionRoot D x / S.sectionRoot C x
  else S.sectionRoot D x / S.sectionRoot C x

variable {C D} {x : Stable m r}

theorem zero (h : x ∈ C.vicinity) : S.sectionRoot C x = 0 ↔ S.val ∈ (reconstruct x).vertices := by
  by_cases a : S.val ∈ C.vertices
  · rw [sectionRoot,dite_eq_left a]
    exact (Tree.axis (strand S a)).vanishes h
  rw [sectionRoot,dite_eq_right a]
  exact iff_of_false one_ne_zero (fun t => a ((h : C.Contraction (reconstruct x)) t))

theorem section_power (h : x ∈ C.vicinity) : S.sectionRoot C x ^ r = S.parameter C (forget x) := by
  by_cases a : S.val ∈ C.vertices
  · rw [sectionRoot,parameter,dite_eq_left a,dite_eq_left a]
    exact (Tree.axis (strand S a)).power h
  rw [sectionRoot,parameter,dite_eq_right a,dite_eq_right a,one_pow]

theorem section_continuous (h : x ∈ C.vicinity) : ContinuousAt (S.sectionRoot C) x := by
  unfold sectionRoot
  split
  · exact (Tree.axis _).continuous h
  exact continuousAt_const

theorem rotate_root (h : x ∈ C.vicinity) (z : Gauge m r) :
    S.sectionRoot C (rotate z x) = (S.factor C z).val.val * S.sectionRoot C x := by
  by_cases a : S.val ∈ C.vertices
  · have e := (Tree.axis (strand S a)).nested (Tree.mem_locus.mpr h)
    have k : rotate z x ∈ C.vicinity := Tree.mem_locus.mp
      (by rw [same_curve.mpr (project_rotate z x)];exact Tree.mem_locus.mpr h)
    rw [sectionRoot,sectionRoot,factor,dite_eq_left a,dite_eq_left a,dite_eq_left a,
      Tree.Axis.formula _ k,Tree.Axis.formula _ h]
    exact e.rotate_root z
  rw [sectionRoot,sectionRoot,factor,dite_eq_right a,dite_eq_right a,dite_eq_right a]
  exact (one_mul _).symm

end Cut

end LeanK6.Divisibility.Moduli
end
