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

public import LeanK6.Moduli.MarkedSpheres.Unity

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
variable {C : Tree m} {U : C.Vertex} {i j k : Fin m} {q : Curves m}

theorem reciprocal (e : i ≠ j) (a : i ≠ k) (h : q.coords i j k ≠ OnePoint.infty) :
    q.coords i k j = quot 1 (value (q.coords i j k)) := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [coords_forget] at h ⊢
  have t := screen_limit x (mem_support.mpr h)
  have s := (quot_continuousAt (a:=1) (b:=screen x i k j) (.inl one_ne_zero)).tendsto.comp
    ((tendsto_const_nhds (x:=(1 : ℂ))).prodMk_nhds t)
  apply tendsto_nhds_unique_of_eventuallyEq (project_tendsto x i k j) s
  exact Eventually.of_forall fun u => by
    have d := sub_ne_zero.mpr (u.confVal_injective.ne e.symm)
    have d' := sub_ne_zero.mpr (u.confVal_injective.ne a.symm)
    change ((normalize u.confVal i k j : ℂ) : OnePoint ℂ) = quot 1 (normalize u.confVal i j k)
    rw [normalize,normalize,quot_of_ne (div_ne_zero d d'),one_div,inv_div]

theorem through_outside (f : C.Fork U.val i j) (out : k ∉ U.val) :
    ∃ V : C.Vertex, C.Fork V.val i k ∧ j ∈ V.val := by
  have g := C.fork (show i ≠ k from fun eq => out (eq ▸ f.left))
  have le := (C.nested f.vertex g.vertex f.left g.left).resolve_right fun sub => out (sub g.right)
  exact ⟨⟨_,g.vertex⟩,g,le f.right⟩

theorem smooth_mem_locus {p : C.Data} (h : p ∈ C.region) :
    (smooth h).classOf ∈ C.locus := by
  intro i j ne
  change C.join i j ⊆ support (smooth h).coord i j
  rw [((smooth h).fork ne).domain]
  exact (smooth_contraction h).lift (C.fork ne)

theorem locus_finite (h : q ∈ C.locus) (f : C.Fork U.val i j) (hk : k ∈ U.val) :
    q.coords i k j ≠ OnePoint.infty :=
  mem_support.mp (h i j f.ne (by rw [f.join_eq];exact hk))

theorem smooth_recover (h : q ∈ C.locus) : (smooth (recover_mem h)).classOf = q := by
  apply Curves.injective
  funext i k j
  by_cases e : i = j
  · subst j
    obtain ⟨x,rfl⟩ := forget_surjective 1 q
    rw [coords_forget,project_diag]
    exact coord_diag _ _ _
  have f : C.Fork (⟨_,(C.fork e).vertex⟩ : C.Vertex).val i j := C.fork e
  by_cases hk : k ∈ C.join i j
  · exact recovered_coord h (U:=⟨_,(C.fork e).vertex⟩) f hk
  obtain ⟨V,g,hj⟩ := through_outside (U:=⟨_,(C.fork e).vertex⟩) f hk
  rw [reciprocal e g.ne (locus_finite (smooth_mem_locus (recover_mem h)) g hj),
    reciprocal e g.ne (locus_finite h g hj)]
  exact congrArg (fun z => quot 1 (value z)) (recovered_coord h g hj)

end Tree

end LeanK6.Divisibility.Moduli
end
