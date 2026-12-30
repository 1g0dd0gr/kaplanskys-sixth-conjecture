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

public import LeanK6.Moduli.MarkedSpheres.Merged

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C : Tree m} {p : C.Data} {S T : Cluster m} {i j k : Fin m}

def smooth (h : p ∈ C.region) : Tree m where
  vertices := retains p
  point := positions p
  stable S v := by
    let V : C.Vertex := ⟨S,retains_subset p v⟩
    refine ⟨first V,first_mem V,second V,(canonical_second V).1,?_⟩
    change positions p V.val _ ≠ positions p V.val _
    rw [position,position,expand_first,expand_second]
    exact zero_ne_one
  separates i j ne := by
    have f := C.fork ne
    obtain ⟨U,u,le,d⟩ := rise p ⟨_,f.vertex⟩ f.left f.right (h _ _ _ f)
    exact ⟨U.val,u,le f.left,le f.right,by rw [position,position]; exact d⟩
  nested h₁ h₂ := C.nested (retains_subset p h₁) (retains_subset p h₂)
  constant := by
    intro S T s t lt i j hi hj
    rw [positions,positions,dite_eq_left (retains_subset p t),dite_eq_left (retains_subset p t)]
    exact collapsed p (V:=⟨S,retains_subset p s⟩) (U:=⟨T,retains_subset p t⟩) s lt hi hj

theorem smooth_contraction (h : p ∈ C.region) : C.Contraction (smooth h) := retains_subset p

theorem smooth_closed (h : p ∈ C.region) (V : C.Node) :
    V.val.val ∈ (smooth h).vertices ↔ p.2 V = 0 := retains_node p V

theorem smooth_chart (h : p ∈ C.region) {U : C.Vertex} (f : C.Fork U.val i j) (hk : k ∈ U.val) :
    (smooth h).coord i k j = ((normalize (expand p U) i k j : ℂ) : OnePoint ℂ) := by
  have g := (smooth h).fork f.ne
  let V := toVertex (smooth_contraction h) ⟨_,g.vertex⟩
  have le : U.val ⊆ V.val := (smooth_contraction h).lift f
  obtain ⟨a,b,e⟩ := expand_ratio p U V le
  have ne : (smooth h).point V.val i ≠ (smooth h).point V.val j := g.split
  have z (l : Fin m) (hl : l ∈ U.val) : (smooth h).point V.val l = a * expand p U l + b :=
    (position p V l).trans (e l hl)
  rw [z i f.left,z j f.right] at ne
  have nz : a ≠ 0 := fun u => ne (by rw [u,zero_mul,zero_mul])
  rw [g.finite (le hk),OnePoint.coe_eq_coe]
  change normalize ((smooth h).point V.val) _ _ _ = _
  rw [normalize,normalize,z i f.left,z j f.right,z k hk,add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub,← mul_sub,← mul_sub,mul_div_mul_left _ _ nz]

theorem smooth_read (h : p ∈ C.region) {U : C.Vertex} (hi : i ∈ U.val) :
    value ((smooth h).coord (first U) i (second U)) = expand p U i := by
  rw [smooth_chart h (anchors U) hi]
  change normalize _ _ _ _ = _
  rw [normalize,expand_first,expand_second,sub_zero,sub_zero,div_one]

end Tree

end LeanK6.Divisibility.Moduli
end
