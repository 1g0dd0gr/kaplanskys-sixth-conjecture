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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPosition
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionChartPoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {K : Type} [Field K] {m : ℕ} {P : Patch m K} {q : P.Needle} {D : Distance m}

namespace Change

variable (M : Change K)

def adjugate : Change K :=
  ⟨M.d,-M.b,-M.c,M.a,by simpa only [neg_mul_neg,mul_comm M.d M.a] using M.det⟩

theorem right_inverse (x : Homogeneous K) : (M.act (M.adjugate.act x)).Agree x := by
  dsimp only [act,adjugate,Homogeneous.Agree]
  ring

end Change

namespace Patch

structure OpenCoordinates (C : Component P K) where
  x : C.cover.U
  y : C.cover.V
  inv : C.cover.l x * C.cover.r y = 1
  near : ∃ g : Polynomial K, LineChart x g
  away : ∃ g : Polynomial K, LineChart y g
  center : C.cover.U →ₐ[K] K
  origin : center x = 0
  point : C.cover.V →ₐ[K] K
  normalization : Change K

namespace OpenCoordinates

variable {C : Component P K} (L : OpenCoordinates C)

abbrev Point (_L : OpenCoordinates C) := Evaluation K C.cover.U C.cover.V

def localCoordinate : L.Point → Homogeneous K
  | .inl j => ⟨1,j L.x,isCoprime_one_left⟩
  | .inr j => .affine (j L.y)

def position (x : L.Point) : PLine K := PLine.mk (L.normalization.act (L.localCoordinate x))

theorem finite_coordinate (t : K) :
    ∃ w : L.Point, (L.localCoordinate w).Agree (.affine t) := by
  let A := C.cover
  obtain ⟨f,hf⟩ := L.near
  obtain ⟨g,hg⟩ := L.away
  rcases hg.point_or_unit t with ⟨j,e⟩|hv
  · exact ⟨.inr j,show j L.y * 1 = t * 1 from by rw [e]⟩
  rcases hf.reciprocal_or_unit t with ⟨i,e⟩|hu
  · exact ⟨.inl i,show (1 : K) * 1 = t * i L.x from by rw [e,mul_one]⟩
  obtain ⟨u,eu⟩ := isUnit_iff_exists_inv'.mp hu
  obtain ⟨v,ev⟩ := isUnit_iff_exists_inv'.mp hv
  have e : A.l (L.x * u) = A.r v := by
    apply (hu.map A.l).mul_left_inj.mp
    rw [← map_mul,mul_assoc,eu,mul_one,map_sub,map_one,map_mul,A.l.commutes]
    have p := congrArg A.r ev
    rw [map_mul,map_sub,A.r.commutes,map_one] at p
    linear_combination -A.l L.x * p + A.r v * L.inv

  obtain ⟨c,hc,kc⟩ := C.constants.constants _ _ e
  have k : (0 : K) = c := by
    have a := congrArg L.center hc
    rw [map_mul,L.origin,zero_mul,L.center.commutes] at a
    exact a
  have ne := congrArg L.point ev
  rw [kc,← k,map_zero,zero_mul,map_zero,map_one] at ne
  exact (zero_ne_one ne).elim

theorem coordinate_onto (x : Homogeneous K) : ∃ w : L.Point, (L.localCoordinate w).Agree x := by
  rcases Homogeneous.finite_or_infty x with ⟨t,e⟩|e
  · obtain ⟨w,hw⟩ := L.finite_coordinate t
    exact ⟨w,hw.trans e.symm⟩
  exact ⟨.inl L.center,
    ((Homogeneous.agree_infinity _).mpr L.origin).trans e.symm⟩

theorem position_surjective : Function.Surjective L.position := by
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  obtain ⟨w,hw⟩ := L.coordinate_onto (L.normalization.adjugate.act x)
  exact ⟨w,PLine.eq.mpr ((L.normalization.congr hw).trans (L.normalization.right_inverse x))⟩

end OpenCoordinates

namespace Parameters

variable (L : Parameters P q D)

def coordinates : OpenCoordinates L.median.toComponent :=
  ⟨L.median.x,L.median.y,L.median.inv,L.median.near,L.median.away,L.median.center,
    L.median.origin,L.label none,L.chart.normalize⟩

theorem position_surjective : Function.Surjective L.position := by
  intro z
  obtain ⟨w,e⟩ := L.coordinates.position_surjective z
  exact ⟨w,by cases w <;> exact e⟩

end Parameters

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
