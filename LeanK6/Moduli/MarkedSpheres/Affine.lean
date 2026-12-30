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

public import LeanK6.Moduli.MarkedSpheres.Expansion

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
variable {C : Tree m}

theorem spot_smooth (U : C.Vertex) (i : Fin m) :
    ContDiff ℂ ⊤ (fun f : C.Shape => spot f U i) := by
  unfold spot pin
  by_cases h : representative U i = second U
  · simp only [ite_eq_left h]
    exact contDiff_const
  simp only [ite_eq_right h]
  split
  · exact contDiff_apply ℂ (fun _ => ℂ) _
  exact contDiff_const

theorem expand_smooth (U : C.Vertex) (i : Fin m) :
    ContDiff ℂ ⊤ (fun p : C.Data => expand p U i) := by
  have s : ContDiff ℂ ⊤ (fun p : C.Data => spot p.1 U i) :=
    (spot_smooth U i).comp contDiff_fst
  by_cases h : ∃ V, Descendant U i V
  · obtain ⟨V,d⟩ := h
    have lt : V.val.val ⊂ U.val := d.1 ▸ C.parent_above V
    simp only [expand_child _ d]
    exact s.add (((contDiff_apply ℂ (fun _ => ℂ) V).comp contDiff_snd).mul (expand_smooth V.val i))
  rw [show (fun p : C.Data => expand p U i) = (fun p : C.Data => spot p.1 U i) from
    funext fun p => by rw [expand,dite_eq_right h,add_zero]]
  exact s
termination_by U.val.card
decreasing_by exact card_lt_card lt

def region (C : Tree m) : Set C.Data :=
  {p | ∀ (U : C.Vertex) i j, C.Fork U.val i j → expand p U i ≠ expand p U j}

theorem region_open (C : Tree m) : IsOpen C.region := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ∀ᶠ q in 𝓝 p, ∀ (U : C.Vertex) i j, C.Fork U.val i j → expand q U i ≠ expand q U j
  simp only [eventually_all]
  exact fun V i j f => (isOpen_ne_fun (expand_smooth V i).continuous
    (expand_smooth V j).continuous).mem_nhds (hp V i j f)

variable (p : C.Data)

theorem expand_ratio (V U : C.Vertex) (le : V.val ⊆ U.val) :
    ∃ a b : ℂ, ∀ i ∈ V.val, expand p U i = a * expand p V i + b := by
  by_cases e : V = U
  · subst U
    exact ⟨1,0,fun _ _ => by rw [one_mul,add_zero]⟩
  obtain ⟨S,hs,sub⟩ := bridge (U:=U) (T:=V) (ssubset_of_subset_of_ne le (fun h => e (Subtype.ext h)))
  have lt : S.val.val ⊂ U.val := hs ▸ C.parent_above S
  obtain ⟨a,b,h⟩ := expand_ratio V S.val sub
  subst U
  refine ⟨p.2 S * a,spot p.1 (C.parent S) (first S.val) + p.2 S * b,fun i hi => ?_⟩
  rw [expand_parent p (sub hi),h i hi]
  ring
termination_by U.val.card
decreasing_by exact card_lt_card lt

end Tree

end LeanK6.Divisibility.Moduli
end
