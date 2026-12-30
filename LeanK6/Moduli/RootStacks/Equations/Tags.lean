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

public import LeanK6.Moduli.RootStacks.Equations.Gather

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic
open scoped Classical

namespace Gather

variable {I J : Type} [Finite I] [Finite J]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]


variable (A : I → Affine)

def indicator (i : I) : (space A).Coord := equiv A (Pi.single i 1)

def tag (x : (space A).Pt R) (i : I) : R := Affine.evaluate x (indicator A i)

theorem tag_push (f : R →ₐ[ℂ] S) (x : (space A).Pt R) (i : I) :
    tag A (Affine.push f x) i = f (tag A x i) := by
  rw [tag,← Affine.comp_evaluate]; rfl

theorem tag_same (i : I) (x : (A i).Pt R) : tag A ((inc A i).app x) i = 1 := by
  rw [tag,indicator,inc_eval,AlgHom.comp_apply,proj_apply,Pi.single_eq_same,map_one]

theorem tag_ne {i j : I} (h : i ≠ j) (x : (A i).Pt R) : tag A ((inc A i).app x) j = 0 := by
  rw [tag,indicator,inc_eval,AlgHom.comp_apply,proj_apply,Pi.single_eq_of_ne h,map_zero]

theorem disjoint [Nontrivial R] {i j : I} (x : (A i).Pt R) (y : (A j).Pt R)
    (e : (inc A i).app x = (inc A j).app y) : i = j := by
  by_contra h
  have b := tag_same A j y
  rw [← e,tag_ne A h] at b
  exact zero_ne_one b

theorem idempotent (x : (space A).Pt R) (i : I) : tag A x i * tag A x i = tag A x i := by
  rw [tag,← map_mul,indicator,← map_mul]
  simp [← Pi.single_mul_left]

theorem sum_indicator [Fintype I] : ∑ i, indicator A i = 1 := by
  unfold indicator
  rw [← map_sum,← (equiv A).map_one]
  apply congrArg
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · rfl
  · intro j _ h; exact Pi.single_eq_of_ne h.symm _
  · simp

theorem sum_tag [Fintype I] (x : (space A).Pt R) : ∑ i, tag A x i = 1 := by
  unfold tag
  rw [← map_sum,sum_indicator,map_one]

theorem tag_span (x : (space A).Pt R) : Ideal.span (Set.range (tag A x)) = ⊤ := by
  let := Fintype.ofFinite I
  rw [Ideal.eq_top_iff_one,← sum_tag A x]
  exact Ideal.sum_mem _ fun i _ => Ideal.subset_span (Set.mem_range_self _)

theorem factor (x : (space A).Pt R) (i : I) (h : IsUnit (tag A x i)) :
    ∃ y : (A i).Pt R, (inc A i).app y = x := by
  let := (Pi.evalAlgHom ℂ (fun j => (A j).Coord) i).toAlgebra
  have := eval_localization (fun j => (A j).Coord) i
  let f := (Affine.evaluate x).comp (equiv A).toAlgHom
  have hu : IsUnit (f (Pi.single i 1)) := h
  let g : (A i).Coord →ₐ[ℂ] R := IsLocalization.Away.liftAlgHom _ hu
  let y := Affine.push g (A i).universal
  have hy : Affine.evaluate y = g := Affine.coord_ext (Affine.push_evaluate _)
  refine ⟨y,(algebraPoints _ _).injective ?_⟩
  change Affine.evaluate _ = _
  rw [inc_eval,hy]
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := (equiv A).surjective b
  rw [AlgHom.comp_apply,proj_apply]
  exact IsLocalization.Away.lift_eq _ hu a

theorem factor_domain [IsDomain R] (x : (space A).Pt R) :
    ∃ (i : I) (y : (A i).Pt R), (inc A i).app y = x := by
  let := Fintype.ofFinite I
  have k : ∃ i, tag A x i ≠ 0 := by
    by_contra! h
    have a := sum_tag A x
    simp [h] at a
  obtain ⟨i,hi⟩ := k
  have e := mul_left_cancel₀ hi ((idempotent A x i).trans (mul_one _).symm)
  exact ⟨i,factor A x i (by rw [e]; exact isUnit_one)⟩

end Gather

end LeanK6.Divisibility.RootAlgebra
end
