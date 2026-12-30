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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ModuliSpace
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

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


open Universal

variable {m : ℕ} (hm : 2 ≤ m)

theorem local_chart [IsLocalRing X.unop] (u : space X ⟶ M m) :
    ∃ (i : TreeIndex m) (f : X ⟶ baseAt (tree i)), send f ≫ (coarse m).into i = u := by
  obtain ⟨i,y,e⟩ := (coarse m).jointly (u.left (IsLocalRing.closedPoint X.unop))
  obtain ⟨v,hv⟩ := factor_open ((coarse m).into i) u (by
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint (R:=X.unop) z).map u.left.continuous).mem_open
      ((coarse m).into i).left.isOpenMap.isOpen_range ⟨y,e⟩)
  obtain ⟨f,rfl⟩ := send_surjective v
  exact ⟨i,f,hv⟩

include hm in
theorem local_data [IsLocalRing X.unop] (x : CrossRatios m X) :
    ∃ d : Data m X.unop, global (S:=X) d = x := by
  obtain ⟨i,f,e⟩ := local_chart ((classify hm X).symm x)
  refine ⟨(raw _).push f.unop.hom.toRingHom,?_⟩
  have t := classify_chart hm i f
  rw [e,Equiv.apply_symm_apply] at t
  exact t.symm

namespace Extension

variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

theorem normalize {x y : K} (h : IsCoprime x y) :
    ∃ (a b : R) (u : K), IsCoprime a b ∧ algebraMap R K a = u * x ∧
      algebraMap R K b = u * y := by
  by_cases hx : x = 0
  · rw [hx,isCoprime_zero_left] at h
    exact ⟨0,1,y⁻¹,⟨0,1,by simp⟩,by rw [hx,map_zero,mul_zero],by rw [map_one,inv_mul_cancel₀ h.ne_zero]⟩
  by_cases hy : y = 0
  · exact ⟨1,0,x⁻¹,⟨1,0,by simp⟩,by rw [map_one,inv_mul_cancel₀ hx],by rw [hy,map_zero,mul_zero]⟩
  rcases ValuationRing.isInteger_or_isInteger R (x / y) with ⟨a,e⟩|⟨a,e⟩
  · exact ⟨a,1,y⁻¹,⟨0,1,by simp⟩,e.trans (by rw [div_eq_mul_inv,mul_comm]),
      by rw [map_one,inv_mul_cancel₀ hy]⟩
  · exact ⟨1,a,x⁻¹,⟨1,0,by simp⟩,by rw [map_one,inv_mul_cancel₀ hx],
      e.trans (by rw [inv_div,div_eq_mul_inv,mul_comm])⟩

theorem extend (d : Data m K) :
    ∃ a : Data m R, (a.push (algebraMap R K)).Rel d := by
  choose n b u h p q using fun i k j => normalize R (d.coprime i k j)
  have e := IsFractionRing.injective R K
  let a : Data m R := {
    num := n
    den := b
    coprime := h
    diag := by intro i k; apply e; rw [p,d.diag,mul_zero,map_zero]
    zero := by intro i j; apply e; rw [p,d.zero,mul_zero,map_zero]
    one := by intro i j ne; apply e; rw [p,q,d.one ne]
    reciprocal := by
      intro i j k r l
      apply e
      rw [map_mul,map_mul,p,p,q,q,mul_mul_mul_comm,d.reciprocal r l,mul_mul_mul_comm]
    flip := by
      intro i j r k
      apply e
      rw [map_mul,map_sub,map_mul,p,q,q,p,← mul_sub,mul_mul_mul_comm,d.flip r k]
      ring
    chain := by
      intro i j a r l k
      apply e
      simp only [map_mul,p,q]
      linear_combination u i k j * u i a j * u i k a * d.chain r l k }
  refine ⟨a,?_⟩
  intro i k j
  change algebraMap R K (n i k j) * _ = _ * algebraMap R K (b i k j)
  rw [p,q]
  ring

end Extension

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
