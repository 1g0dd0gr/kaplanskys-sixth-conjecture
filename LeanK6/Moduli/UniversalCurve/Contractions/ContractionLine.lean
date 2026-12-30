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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPatch
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverCover
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.TwoOpens
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

open Polynomial

variable {K U : Type} [Field K] [CommRing U] [Algebra K U]

namespace LineChart

variable {x : U} {f : K[X]}

theorem point_ext (h : LineChart x f) {u v : U →ₐ[K] K} (e : u x = v x) : u = v := by
  ext z
  obtain ⟨n,p,hp⟩ := h.clear z
  have eu := image u hp
  have ev := image v hp
  rw [e] at eu
  exact ((h.image_unit v).pow n).mul_left_inj.mp (eu.trans ev.symm)

theorem principal (h : LineChart x f) {u : U →ₐ[K] K} (hx : u x = 0)
    {z : U} (hz : u z = 0) : x ∣ z := by
  obtain ⟨n,p,hp⟩ := h.clear z
  have e := image u hp
  rw [hx,hz,zero_mul,← coeff_zero_eq_aeval_zero] at e
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr e.symm
  rw [hq,map_mul,aeval_X] at hp
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv'.mp (h.unit.pow n)
  exact ⟨w * aeval x q,by linear_combination w * hp - z * hw⟩

end LineChart

theorem isUnit_of_geometric {R : Type} [CommRing R] (x : R)
    (e : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K), f x ≠ 0) :
    IsUnit x := by
  by_contra ne
  obtain ⟨M,hM,l⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp ne)
  let := Ideal.Quotient.field M
  have h : Ideal.Quotient.mk M x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (l (Ideal.subset_span (Set.mem_singleton x)))
  exact e (AlgebraicClosure (R ⧸ M))
    ((algebraMap _ _).comp (Ideal.Quotient.mk M)) (by rw [RingHom.comp_apply,h,map_zero])

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
