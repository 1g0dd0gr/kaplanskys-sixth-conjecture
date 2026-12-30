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

public import LeanK6.Moduli.RootStacks.Rotations.TurnAdapters
public import LeanK6.Moduli.RootStacks.Rotations.TurnCoarse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable {C D : Tree 3} [NeZero r] {x y : Stable 3 r} {p q : ArrayAt 3 ℂˣ}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable [Algebra ℂ R] [Algebra ℂ S]

def intact (m : ℕ) : Focus m m := ⟨id, fun _ => True, fun _ _ _ => rfl⟩

theorem refPivot (T : Tree m) (A : Distance m) :
    Pivot (intact m) T A (anchorPair (forkVertex T A)) where
  visible := ⟨trivial,trivial,A.ne⟩
  same h := same_everywhere (same_anchor T A) h

def ticks (z : Coarse T R) : ArrayAt m Rˣ :=
  array (fun A => (refPivot T A).unit z) 1

theorem ticks_map (f : R →+* S) (z : Coarse T R) :
    (fun i j => Units.map f.toMonoidHom (ticks z i j)) = ticks (z.push f) := by
  funext i j
  by_cases b : i = j
  · subst j
    rw [ticks,ticks,array_diag,array_diag];exact map_one _
  rw [ticks,ticks,array,array,dite_eq_left b,dite_eq_left b]
  exact (refPivot T ⟨i,j,b⟩).unit_map f z

def ratios (h : x ∈ C.vicinity) : ArrayAt 3 ℂˣ :=
  array (reference h) 1

theorem ratios_adapted (h : x ∈ C.vicinity) : Adapted C x (ratios h) := by
  intro A B e
  rw [ratios,array_edge,array_edge,Units.val_div_eq_div_val]
  apply (div_eq_iff (reference h B).ne_zero).mpr
  change A.quotientRoot (anchorPair (forkVertex C A)) x =
    A.quotientRoot B x * B.quotientRoot (anchorPair (forkVertex C B)) x
  rw [Distance.chain (same_everywhere e (mem_locus.mpr h)).le
      (same_everywhere (same_anchor C B) (mem_locus.mpr h)).le,same_vertex e]

theorem ratios_power (h : x ∈ C.vicinity) (z : Coarse C ℂ) (e : forget x = z.curve) :
    (fun i j => ratios h i j ^ r) = ticks z := by
  funext i j
  by_cases b : i = j
  · subst j
    rw [ticks,ratios,array_diag,array_diag];exact one_pow _
  rw [ratios,ticks,array,array,dite_eq_left b,dite_eq_left b]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact (refPivot C ⟨i,j,b⟩).power x z e

def signs (R : Type) [CommRing R] : ArrayAt 3 Rˣ := fun i j => if i ≤ j then 1 else -1

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem signs_map (f : R →+* S) :
    (fun i j => Units.map f.toMonoidHom (signs R i j)) = signs S := by
  funext i j
  apply Units.ext
  change f (↑(signs R i j)) = (signs S i j).val
  unfold signs
  split <;> simp

theorem orientation_power (r : ℕ) [NeZero r] :
    (fun i j => orientation r i j ^ r) = signs ℂ := by
  funext i j
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact orientation_pow _ _

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
