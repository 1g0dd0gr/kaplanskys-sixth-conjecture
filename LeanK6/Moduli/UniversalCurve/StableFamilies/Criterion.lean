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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Valuation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {m : ℕ} (hm : 2 ≤ m)

include hm in
theorem extension_map {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ R] [Algebra ℂ K]
    (f : spec K ⟶ spec R) (hf : f.unop.hom.toRingHom = algebraMap R K)
    (u : space (spec K) ⟶ M m) :
    ∃! v : space (spec R) ⟶ M m, send f ≫ v = u := by
  obtain ⟨a,e⟩ := local_data hm (classify hm _ u)
  obtain ⟨b,hb⟩ := Extension.extend R (show Data m K from a)
  let v := (classify hm (spec R)).symm (global (S:=spec R) b)
  have h : send f ≫ v = u := by
    apply (classify hm _).injective
    rw [classify_natural,← e]
    unfold v
    rw [Equiv.apply_symm_apply,pull_global,global_iff,hf]
    exact hb
  refine ⟨v,h,?_⟩
  intro w hw
  obtain ⟨c,g⟩ := local_data hm (classify hm _ w)
  have l := congrArg (classify hm (spec K)) (hw.trans h.symm)
  rw [classify_natural,classify_natural,← g] at l
  unfold v at l
  rw [Equiv.apply_symm_apply,pull_global,pull_global,global_iff,hf] at l
  apply (classify hm _).injective
  unfold v
  rw [Equiv.apply_symm_apply,← g,global_iff]
  intro i j k
  apply IsFractionRing.injective R K
  rw [map_mul,map_mul]
  exact l i j k

include hm in
theorem criterion : ValuativeCriterion (M m).hom := by
  intro D
  let φ : ℂ →+* D.R := (Spec.preimage D.i₂).hom
  let := φ.toAlgebra
  let := ((algebraMap D.R D.K).comp φ).toAlgebra
  let f : spec D.K ⟶ spec D.R :=
    (CommAlgCat.ofHom (show D.R →ₐ[ℂ] D.K from
      { __ := algebraMap D.R D.K, commutes' _ := rfl })).op
  have h : (space (spec D.R)).hom = D.i₂ := Spec.map_preimage D.i₂
  let u : space (spec D.K) ⟶ M m := Over.homMk D.i₁
    (D.commSq.w.trans (by rw [← h];exact Over.w (send f)))
  obtain ⟨v,hv,l⟩ := extension_map hm f rfl u
  let w : D.commSq.LiftStruct := {
    l := v.left
    fac_left := congrArg (fun a : space (spec D.K) ⟶ M m => a.left) hv
    fac_right := (Over.w v).trans h }
  refine ⟨⟨⟨w⟩,?_⟩⟩
  intro z
  let a : space (spec D.R) ⟶ M m := Over.homMk z.l (z.fac_right.trans h.symm)
  exact CommSq.LiftStruct.ext (congrArg (fun b : space (spec D.R) ⟶ M m => b.left)
    (l a (over_ext z.fac_left)))

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
