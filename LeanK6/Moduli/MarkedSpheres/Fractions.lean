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

public import LeanK6.Moduli.MarkedSpheres.Inverse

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
variable {C : Tree m} {U : C.Vertex} {i j k : Fin m} {p : C.Data}

theorem frac_ne (h : p ∈ C.region) (f : C.Fork U.val i j) :
    expand p U j - expand p U i ≠ 0 := sub_ne_zero.mpr (h U i j f).symm

theorem frac_in (h : p ∈ C.region) (f : C.Fork U.val i j) (hk : k ∈ U.val) :
    (smooth h).coord i k j =
      quot (expand p U k - expand p U i) (expand p U j - expand p U i) := by
  rw [smooth_chart h f hk,quot_of_ne (frac_ne h f),normalize]

theorem frac_out (h : p ∈ C.region) (f : C.Fork U.val i k) (hj : j ∈ U.val) (ne : i ≠ j) :
    (smooth h).coord i k j =
      quot (expand p U k - expand p U i) (expand p U j - expand p U i) := by
  have t := reciprocal ne f.ne (locus_finite (smooth_mem_locus h) f hj)
  change (smooth h).coord i k j = quot 1 (value ((smooth h).coord i j k)) at t
  rw [t,smooth_chart h f hj,value_coe,normalize]
  by_cases z : expand p U j - expand p U i = 0
  · simp [quot,z]
  rw [quot_of_ne (div_ne_zero z (frac_ne h f)),quot_of_ne z,one_div,inv_div]

theorem common (C : Tree m) (e : i ≠ j) (k : Fin m) :
    ∃ U : C.Vertex, (C.Fork U.val i j ∧ k ∈ U.val) ∨ (C.Fork U.val i k ∧ j ∈ U.val) := by
  let V : C.Vertex := ⟨_,(C.fork e).vertex⟩
  have f : C.Fork V.val i j := C.fork e
  by_cases hk : k ∈ V.val
  · exact ⟨V,.inl ⟨f,hk⟩⟩
  obtain ⟨U,g,hj⟩ := through_outside f hk
  exact ⟨U,.inr ⟨g,hj⟩⟩

theorem rational (C : Tree m) (i k j : Fin m) :
    ∃ a b : C.Data → ℂ, ContDiff ℂ ⊤ a ∧ ContDiff ℂ ⊤ b ∧ ∀ p : C.Data, ∀ h : p ∈ C.region,
      (a p ≠ 0 ∨ b p ≠ 0) ∧ (smooth h).coord i k j = quot (a p) (b p) := by
  by_cases e : i = j
  · subst j
    exact ⟨fun _ => 0,fun _ => 1,contDiff_const,contDiff_const,fun _ _ =>
      ⟨Or.inr one_ne_zero,by rw [coord_diag,quot_of_ne one_ne_zero,zero_div]⟩⟩
  obtain ⟨U,d⟩ := C.common e k
  refine ⟨_,_,(expand_smooth U k).sub (expand_smooth U i),
    (expand_smooth U j).sub (expand_smooth U i),fun p h => ?_⟩
  rcases d with ⟨f,hk⟩|⟨f,hj⟩
  · exact ⟨Or.inr (frac_ne h f),frac_in h f hk⟩
  exact ⟨Or.inl (frac_ne h f),frac_out h f hj e⟩

def plumb (C : Tree m) (p : C.Data) : Curves m :=
  if h : p ∈ C.region then (smooth h).classOf else C.classOf

theorem plumb_eq (h : p ∈ C.region) : C.plumb p = (smooth h).classOf := dite_eq_left h

end Tree

end LeanK6.Divisibility.Moduli
end
