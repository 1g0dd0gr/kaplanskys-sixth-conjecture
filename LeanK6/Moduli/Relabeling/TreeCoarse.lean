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

public import LeanK6.Moduli.Relabeling.TreeData

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Moduli Finset
open scoped Classical

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

open Ratios
open Ratios.Data (coordinates)

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
variable {T U : Tree m}

def coarse (q : Coarse T R) : Coarse (tree σ T) R :=
  (fits σ (Data.fits q)).chart

theorem coordinates_coarse (q : Coarse T R) :
    (coordinates (coarse σ q)).Rel (data σ (coordinates q)) :=
  (fits σ (Data.fits q)).represents

theorem coarse_push (q : Coarse T R) (f : R →+* S) :
    coarse σ (q.push f) = (coarse σ q).push f := by
  apply Data.eq_of_rel
  rw [← Data.coordinates_push]
  refine (coordinates_coarse σ (q.push f)).trans ?_
  rw [← Data.coordinates_push,data_push]
  exact ((coordinates_coarse σ q).push f).symm

theorem coarse_read (q : Coarse T R) (i k j : Fin m) :
    (coordinates (coarse σ q)).read i k j =
      (coordinates q).read (σ.symm i) (σ.symm k) (σ.symm j) :=
  (coordinates_coarse σ q).read i k j

theorem coarse_slope (q : Coarse T R) (A B : Distance m) :
    (coordinates (coarse σ q)).slope A B =
      (coordinates q).slope (dist σ.symm A) (dist σ.symm B) :=
  (coordinates_coarse σ q).slope A B

theorem coarse_slope_apply (q : Coarse T R) (A B : Distance m) :
    (coordinates (coarse σ q)).slope (dist σ A) (dist σ B) =
      (coordinates q).slope A B := by
  rw [coarse_slope,dist_symm,dist_symm]

variable {q : Coarse T R} {p : Coarse U R}

theorem common (h : q.Common p) : (coarse σ q).Common (coarse σ p) :=
  Data.common_iff.mpr <| (coordinates_coarse σ q).trans <|
    (rel σ (Data.common_iff.mp h)).trans (coordinates_coarse σ p).symm

theorem common_iff : (coarse σ q).Common (coarse σ p) ↔ q.Common p := by
  refine ⟨fun h => Data.common_iff.mpr ((rel_iff σ _ _).mp ?_),common σ⟩
  exact (coordinates_coarse σ q).symm.trans <|
    (Data.common_iff.mp h).trans (coordinates_coarse σ p)

theorem coarse_meets (q : Coarse T R) (U : Tree m) :
    (coarse σ q).Meets (tree σ U) ↔ q.Meets U := by
  rw [← Data.fits_iff,← Data.fits_iff,← fits_iff σ (coordinates q) U]
  exact ⟨fun h => h.transfer (coordinates_coarse σ q),
    fun h => h.transfer (coordinates_coarse σ q).symm⟩

theorem coarse_move (h : q.Meets U) :
    coarse σ (q.move U h) = (coarse σ q).move (tree σ U) ((coarse_meets σ q U).mpr h) :=
  (common σ (q := q) (p := q.move U h) ⟨h,rfl⟩).eq

theorem coarse_heq (e : T = U) (h : (coordinates q).Rel (coordinates p)) : HEq q p := by
  subst U
  exact heq_of_eq (Data.eq_of_rel h)

theorem coarse_symm (q : Coarse T R) : HEq (coarse σ.symm (coarse σ q)) q := by
  apply coarse_heq (tree_symm σ T)
  refine (coordinates_coarse σ.symm (coarse σ q)).trans ?_
  simpa only [data_symm] using rel σ.symm (coordinates_coarse σ q)

theorem coarse_apply_symm (q : Coarse T R) : HEq (coarse σ (coarse σ.symm q)) q :=
  coarse_symm σ.symm q

theorem coarse_symm_common (q : Coarse T R) : (coarse σ.symm (coarse σ q)).Common q := by
  apply Data.common_iff.mpr
  refine (coordinates_coarse σ.symm (coarse σ q)).trans ?_
  simpa only [data_symm] using rel σ.symm (coordinates_coarse σ q)

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
