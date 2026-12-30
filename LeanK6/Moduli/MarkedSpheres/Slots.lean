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

public import LeanK6.Moduli.MarkedSpheres.Normal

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
variable {C : Tree m} {U : C.Vertex} {i j : Fin m}

abbrev Slot (U : C.Vertex) := {i // Canonical U i ∧ i ≠ first U ∧ i ≠ second U}

abbrev Free (C : Tree m) := Σ U : C.Vertex, Slot U

abbrev Shape (C : Tree m) := C.Free → ℂ
abbrev Lengths (C : Tree m) := C.Node → ℂ
abbrev Data (C : Tree m) := C.Shape × C.Lengths

def pin (f : C.Shape) (U : C.Vertex) (i : Fin m) : ℂ :=
  if i = second U then 1 else
  if h : Canonical U i ∧ i ≠ first U ∧ i ≠ second U then f ⟨U,i,h⟩ else 0

def spot (f : C.Shape) (U : C.Vertex) (i : Fin m) : ℂ :=
  pin f U (representative U i)

variable (f : C.Shape)

theorem spot_first (U : C.Vertex) : spot f U (first U) = 0 := by
  simp [spot,(canonical_first U).rep,pin,(anchors U).ne]

theorem spot_second (U : C.Vertex) : spot f U (second U) = 1 := by
  simp [spot,(canonical_second U).rep,pin]

theorem spot_slot (s : C.Free) : spot f s.1 s.2.val = f s := by
  obtain ⟨U,i,h⟩ := s
  change spot f U i = _
  rw [spot,h.1.rep,pin,ite_eq_right h.2.2,dite_eq_left h]

theorem spot_same (hi : i ∈ U.val) (hj : j ∈ U.val) (e : C.point U.val i = C.point U.val j) :
    spot f U i = spot f U j := by rw [spot,spot,rep_eq hi hj e]

theorem spot_continuous (U : C.Vertex) (i : Fin m) : Continuous fun f : C.Shape => spot f U i := by
  unfold spot pin
  by_cases h : representative U i = second U
  · simpa only [ite_eq_left h] using (continuous_const (X:=C.Shape) (y:=(1:ℂ)))
  simp only [ite_eq_right h]
  split
  · exact continuous_apply _
  exact continuous_const

theorem spot_continuous' (U : C.Vertex) (i : Fin m) :
    Continuous fun p : C.Data => spot p.1 U i :=
  (spot_continuous U i).comp continuous_fst

end Tree

end LeanK6.Divisibility.Moduli
end
