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

public import LeanK6.Moduli.MarkedSpheres.Retain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Grafted

variable {t s n a : ℕ} (J : Join t s n a)

def outMap : Fin t ↪ Fin n where
  toFun i := (out_onto J i).choose
  inj' := Function.LeftInverse.injective (g:=J.out) (fun i => (out_onto J i).choose_spec)

def inMap : Fin s ↪ Fin n where
  toFun i := (into_onto J i).choose
  inj' := Function.LeftInverse.injective (g:=J.into) (fun i => (into_onto J i).choose_spec.2)

@[simp] theorem out_choice (i : Fin t) : J.out (outMap J i) = i :=
  (out_onto J i).choose_spec

@[simp] theorem in_choice (i : Fin s) : J.into (inMap J i) = i :=
  (into_onto J i).choose_spec.2

theorem inMap_mem (i : Fin s) : inMap J i ∈ run n a s :=
  (into_onto J i).choose_spec.1

theorem outMap_mem (i : Fin n) : outMap J (J.out i) ∈ run n a s ↔ i ∈ run n a s := by
  rw [← out_eq J, out_choice,out_eq J]

theorem outMap_eq {i : Fin n} (h : i ∉ run n a s) : outMap J (J.out i) = i := by
  by_contra ne
  exact J.out_ne ne (fun u => h u.2) (out_choice J _)

theorem inMap_eq {i : Fin n} (h : i ∈ run n a s) : inMap J (J.into i) = i := by
  by_contra ne
  exact J.into_ne ne (inMap_mem J _) h (in_choice J _)

theorem out_retain (C : Curves t) (D : Curves s) :
    Curves.retain (outMap J) (clutch J C D) = C := by
  apply Curves.injective
  rw [Curves.retain_coords,clutch_coords]
  funext i k j
  dsimp only [Join.ratio]
  split_ifs with h hk e
  · have e : i = j := by simpa using J.out_same h.1 h.2
    rw [e]
    obtain ⟨A⟩ := C
    obtain ⟨B⟩ := D
    exact (B.coord_diag _ _).trans (A.coord_diag _ _).symm
  · have v := (outMap J).injective e
    rw [v]
    obtain ⟨A⟩ := C
    exact (A.coord_diag _ _).symm
  · exact False.elim (e (congrArg _ (by simpa using J.out_same h.1 h.2 : i = j)))
  · simp

theorem in_retain (C : Curves t) (D : Curves s) :
    Curves.retain (inMap J) (clutch J C D) = D := by
  apply Curves.injective
  rw [Curves.retain_coords,clutch_coords]
  funext i k j
  simp [Join.ratio, inMap_mem]

theorem clutch_injective : Function.Injective (fun q : Curves t × Curves s => clutch J q.1 q.2) :=
  Function.LeftInverse.injective (g:=fun q => (Curves.retain (outMap J) q,Curves.retain (inMap J) q))
    (fun _ => Prod.ext (out_retain J _ _) (in_retain J _ _))

end Grafted

end LeanK6.Divisibility.Moduli
end
