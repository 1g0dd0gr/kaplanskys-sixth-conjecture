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

public import LeanK6.Moduli.MarkedSpheres.Outgoing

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

def split_slot (U : C.Vertex) : Slot U ⊕ Bool ≃ {i // Canonical U i} where
  toFun s := match s with
    | .inl i => ⟨i.val,i.property.1⟩
    | .inr false => ⟨first U,canonical_first U⟩
    | .inr true => ⟨second U,canonical_second U⟩
  invFun i := if a : i.val = first U then .inr false else
    if b : i.val = second U then .inr true else .inl ⟨i.val,i.property,a,b⟩
  left_inv s := by
    rcases s with i|(_|_)
    · simp [i.property.2.1,i.property.2.2]
    · simp
    simp [(anchors U).ne.symm]
  right_inv i := by
    by_cases a : i.val = first U
    · simp [a]
      exact Subtype.ext a.symm
    by_cases b : i.val = second U
    · simp [b,(anchors U).ne.symm]
      exact Subtype.ext b.symm
    simp [a,b]

theorem slot_card (C : Tree m) :
    Fintype.card C.Outgoing = Fintype.card C.Free + Fintype.card C.Vertex * 2 := by
  rw [Fintype.card_sigma,Fintype.card_sigma]
  have e (U : C.Vertex) :
      Fintype.card {i // Canonical U i} = Fintype.card (Slot U) + 2 := by
    rw [← Fintype.card_congr (split_slot U),Fintype.card_sum,Fintype.card_bool]
  simp only [e,sum_add_distrib,sum_const,card_univ,smul_eq_mul]

def split_root (C : Tree m) (hm : 2 ≤ m) : C.Vertex ≃ Option C.Node where
  toFun V := if h : V.val = univ then none else some ⟨V,h⟩
  invFun V := V.elim (C.top hm) Subtype.val
  left_inv V := by
    dsimp only
    by_cases h : V.val = univ
    · rw [dite_eq_left h]
      exact Subtype.ext h.symm
    rw [dite_eq_right h]
    rfl
  right_inv v := by
    cases v with
    | none => simp [top]
    | some v => simp [v.property]

theorem dimension (C : Tree m) (hm : 2 ≤ m) :
    Module.finrank ℂ C.Data = m - 2 := by
  have e := C.outgoing_card hm
  rw [slot_card,Fintype.card_congr (C.split_root hm),Fintype.card_option] at e
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi]
  omega

theorem dimension_marked (C : Tree m) (hm : 2 ≤ m) :
    Module.finrank ℂ C.Data + 3 = m + 1 := by rw [C.dimension hm];omega

end Tree

end LeanK6.Divisibility.Moduli
end
