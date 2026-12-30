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

public import LeanK6.Moduli.RootStacks.Equations.Atlas
public import LeanK6.Moduli.RootStacks.Equations.Separation
public import LeanK6.Moduli.Stacks.Properness.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {U : Tree m} [Fact (2 ≤ m)] [NeZero r]

theorem descend_arrow (φ : R →ₐ[ℂ] S) (hi : Function.Injective φ)
    (hc : ∀ (w : S) (u : R), w ^ r = φ u → ∃ a : R, φ a = w)
    {x : Slice T r R} {y : Slice U r R}
    (f : Slice.Arrow (x.push φ.toRingHom) (y.push φ.toRingHom)) :
    ∃ g : Slice.Arrow x y, Slice.Arrow.push φ g = f := by
  have b : x.base.Common y.base := by
    apply Coarse.Common.pull φ.toRingHom hi
    rw [← Slice.base_push,← Slice.base_push]
    exact f.base
  have k (i : Index m) : (f.scale i : S) ^ r = φ (b.weight Fact.out i) := by
    refine (congrArg Units.val (f.linear i)).trans ?_
    refine Eq.trans ?_ (congrArg Units.val (b.weight_push φ.toRingHom Fact.out i)).symm
    congr 2 <;> exact Slice.base_push _ _
  choose a ha using fun i => hc _ _ (k i)
  have e (i : Index m) : a i ^ r = (b.weight Fact.out i : R) := hi (by rw [map_pow,ha,k])
  have u (i : Index m) : IsUnit (a i) :=
    (isUnit_pow_iff (NeZero.ne r)).mp (by rw [e]; exact Units.isUnit _)
  have s (i : Index m) : a i * y.sectionVal i = x.sectionVal i := by
    apply hi
    rw [map_mul,ha]
    have j := f.sections i
    rw [Slice.section_push,Slice.section_push] at j
    exact j
  exact ⟨⟨b,fun i => (u i).unit,fun i => Units.ext (e i),s⟩,Slice.Arrow.ext fun i => Units.ext (ha i)⟩

variable {K : Type} [Field K] [Algebra ℂ K]
variable (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K]

omit [Fact (2 ≤ m)] [Algebra ℂ K] [Algebra ℂ O] [IsScalarTower ℂ O K] in
theorem root_in (w : K) (u : O) (h : w ^ r = algebraMap O K u) :
    ∃ a : O, algebraMap O K a = w :=
  IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.of_pow (NeZero.pos r)
    (show IsIntegral O (w ^ r) by rw [h]; exact isIntegral_algebraMap))

theorem descend_point {a : ArrowPoint T U r K} {x : Slice T r O} {y : Slice U r O}
    (s : a.source = x.push (algebraMap O K)) (t : a.target = y.push (algebraMap O K)) :
    ∃ b : ArrowPoint T U r O, b.source = x ∧ b.target = y ∧
      ArrowPoint.push (IsScalarTower.toAlgHom ℂ O K) b = a := by
  obtain ⟨p,q,f⟩ := a
  change p = _ at s
  change q = _ at t
  subst p q
  obtain ⟨g,rfl⟩ := descend_arrow (IsScalarTower.toAlgHom ℂ O K)
    (fun _ _ h => Subtype.ext h) (root_in O) f
  exact ⟨⟨x,y,g⟩,rfl,rfl,rfl⟩

open Affine

theorem valuative_diagonal (x : (chart T r).Pt O) (y : (chart U r).Pt O)
    (a : (arrowChart T U r).Pt K)
    (s : (source T U r).app a = generic O x) (t : (target T U r).app a = generic O y) :
    ∃! b : (arrowChart T U r).Pt O, (source T U r).app b = x ∧
      (target T U r).app b = y ∧ generic O b = a := by
  have e : (arrowPoints T U r K a).source = (chartPoints T r O x).push (algebraMap O K) := by
    rw [← source_points,s,generic,chart_natural]
    rfl
  have f : (arrowPoints T U r K a).target = (chartPoints U r O y).push (algebraMap O K) := by
    rw [← target_points,t,generic,chart_natural]
    rfl
  obtain ⟨z,zs,zt,e⟩ := descend_point O e f
  obtain ⟨b,hb⟩ := (arrowPoints T U r O).surjective z
  refine ⟨b,⟨?_,?_,?_⟩,fun v hv => generic_injective O (hv.2.2.trans ?_)⟩
  · apply (chartPoints T r O).injective
    rw [source_points,hb,zs]
  · apply (chartPoints U r O).injective
    rw [target_points,hb,zt]
  · apply (arrowPoints T U r K).injective
    rw [generic,arrow_natural,hb,e]
  · apply (arrowPoints T U r K).injective
    rw [generic,arrow_natural,hb,e]

end LeanK6.Divisibility.RootAlgebra
end
