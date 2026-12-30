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

public import LeanK6.Moduli.UniversalCurve.Components.NodeTangent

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

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open TrivSqZeroExt Data.Moving

variable {d : Data m S.unop} {i : Fin m} {A B : Distance m}
variable {p : AffineFiber (S:=S) d} {x : S.unop}

theorem slope_change (h : d.contains A B) (f : T ⟶ S) :
    (imageOf d f).slope A B = f.unop.hom (d.slope A B) := by
  unfold Data.slope
  rw [map_sub]
  exact congrArg₂ (· - ·) (Data.Reads.push h.2 f.unop.hom.toRingHom).read_eq
    (Data.Reads.push h.1 f.unop.hom.toRingHom).read_eq

theorem finite_increment (h : d.contains A B) (g : d.reaches A i)
    (e : FiniteAt p A (d.read A.a i A.b + x)) :
    FiniteAt p B (d.read B.a i B.b + d.slope A B * x) := by
  intro T f u l
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  let k := f.unop.hom.toRingHom
  have t := e f _ l
  have a : d.reaches B i := Data.reads
    (Data.Reads.compose B.ne A.ne h.1 h.2 g).unit
  rw [PLine.map_affine,map_add,← (Data.Reads.push g k).read_eq] at t
  rw [PLine.map_affine,map_add,map_mul,← (Data.Reads.push a k).read_eq]
  have hz := (Components.eval_finite q A.ne _).mp t
  have b : (imageOf d f).contains A B := ⟨reach_push h.1 k,reach_push h.2 k⟩
  have r := transport_increment b (reach_push g k) hz
  rw [slope_change h f] at r
  exact (Components.eval_finite q _ _).mpr r

theorem north_increment (h : d.contains B A) (e : NorthAt p A x) (l : x^2 = 0) :
    NorthAt p B (d.slope B A * x) := by
  intro T f u r
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  let k := f.unop.hom.toRingHom
  have t := e f _ r
  rw [reciprocal_map] at t
  rw [reciprocal_map,map_mul]
  have hz := (Components.eval_reciprocal q A.ne _).mp t
  have b : (imageOf d f).contains B A := ⟨reach_push h.1 k,reach_push h.2 k⟩
  have y := reciprocal_change b hz (by rw [← map_pow,l,map_zero])
  rw [slope_change h f] at y
  exact (Components.eval_reciprocal q _ _).mpr y

theorem input_transition (h : At d (some i) A) (g : At d (some i) B) (u : S.unop) :
    (tangentFrame (S:=S) g).symm (tangentFrame h u) = d.slope A B * u := by
  apply (tangentFrame (S:=S) g).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have ha : Input d i A := h
  have hb : Input d i B := g
  have h₁ := h.covers g
  apply input_unique hb.dual (x:=inr (d.slope A B * u)) (fun _ _ => unit_near _ _)
  · rw [← inl_inr,← dual_slope h₁]
    apply finite_increment (dual_contains h₁) (dual_reaches ha.finite)
    rw [dual_read_eq ha.finite]
    exact finite_tangent h u
  · rw [dual_read_eq hb.finite]
    exact finite_tangent g _

theorem output_transition (h : At d none A) (g : At d none B) (u : S.unop) :
    (tangentFrame (S:=S) g).symm (tangentFrame h u) = d.slope B A * u := by
  apply (tangentFrame (S:=S) g).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have hb : Output d B := g
  apply output_unique hb.dual (x:=inr (d.slope B A * u)) (fun _ => unit_near _ _)
  · rw [← inl_inr,← dual_slope (g.covers h)]
    exact north_increment (dual_contains (g.covers h)) (output_tangent h u)
      (by rw [pow_two,inr_mul_inr])
  · exact output_tangent g _

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
