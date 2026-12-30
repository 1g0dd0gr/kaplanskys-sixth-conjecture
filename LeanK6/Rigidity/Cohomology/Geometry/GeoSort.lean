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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoCoherent
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Lexicographic order in the plane is used only as a sorting convention,
not as its topology. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


def key (x : Conf m) (i : Fin m) : ℝ ×ₗ ℝ :=
  toLex ((x.val i).re,(x.val i).im)

theorem key_injective (x : Conf m) : Function.Injective (key x) := by
  intro i j h
  exact x.property (Complex.ext (congrArg (fun p => (ofLex p).1) h)
    (congrArg (fun p => (ofLex p).2) h))

def rank (x : Conf m) : Perm m := Tuple.sort (key x)

theorem ranked (x : Conf m) : StrictMono (key x ∘ rank x) := by
  intro i j h
  exact lt_of_le_of_ne (Tuple.monotone_sort (key x) h.le)
    (((key_injective x).comp (rank x).injective).ne h.ne)

theorem rank_unique (x : Conf m) (σ : Perm m) (h : StrictMono (key x ∘ σ)) : rank x = σ :=
  Equiv.Perm.ext (fun i => key_injective x
    (congrFun (Tuple.unique_monotone (ranked x).monotone h.monotone) i))

theorem rank_permute (x : Conf m) (σ : Perm m) :
    rank (permute σ x) = σ⁻¹ * rank x := by
  apply rank_unique
  change StrictMono (key x ∘ ⇑(σ * (σ⁻¹ * rank x)))
  rw [mul_inv_cancel_left]
  exact ranked x

theorem rank_lt (x : Conf m) (i j : Fin m) :
    (rank x).symm i < (rank x).symm j ↔
    (x.val i).re < (x.val j).re ∨
    (x.val i).re = (x.val j).re ∧ (x.val i).im < (x.val j).im := by
  rw [← (ranked x).lt_iff_lt,Function.comp_apply,Function.comp_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,Prod.Lex.lt_iff]
  rfl

theorem rank_increasing (x : Conf m) (σ : Perm m)
    (h : StrictMono (fun i => (x.val (σ i)).re)) : rank x = σ :=
  rank_unique x σ (fun _ _ hij => Prod.Lex.lt_iff.mpr (.inl (h hij)))

theorem rank_origin (m : ℕ) : rank (origin m) = 1 := by
  apply rank_increasing
  intro i j h
  change (i.val : ℝ) < j.val
  exact Nat.cast_lt.mpr h

end LeanK6.PeriodMaps.Sphere.Geo
