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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverReflect

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

open Polynomial

variable {K U V W : Type} [Field K] [CommRing U] [CommRing V] [CommRing W]
    [Algebra K U] [Algebra K V] [Algebra K W]

namespace LineChart

theorem of_localization (U : Type) [CommRing U] [Algebra K U] [Algebra K[X] U]
    [IsScalarTower K K[X] U] (f : K[X]) [IsLocalization.Away f U] :
    LineChart (algebraMap K[X] U X) f := by
  have he : aeval (R:=K) (algebraMap K[X] U X) = IsScalarTower.toAlgHom K K[X] U := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  unfold LineChart
  rw [he,show (IsScalarTower.toAlgHom K K[X] U).toRingHom.toAlgebra =
    (inferInstance : Algebra K[X] U) from toAlgebra_algebraMap]
  infer_instance

theorem extension {x : U} {z : W} {f : K[X]} (hx : LineChart x f) (hz : IsUnit (aeval z f)) :
    ∃! l : U →ₐ[K] W, l x = z := by
  let := (aeval (R:=K) x).toRingHom.toAlgebra
  have : IsLocalization.Away f U := hx
  have : IsScalarTower K K[X] U := IsScalarTower.of_algebraMap_eq fun c => (aeval_C x c).symm
  let l : U →ₐ[K] W := IsLocalization.Away.liftAlgHom f (f:=aeval z) hz
  have e (p : K[X]) : l (aeval x p) = aeval z p :=
    IsLocalization.Away.lift_eq f (g:=(aeval z).toRingHom) hz p
  refine ⟨l,?_,fun m hm => ?_⟩
  · simpa using e X
  change m x = z at hm
  ext u
  obtain ⟨n,p,hp⟩ := hx.clear u
  apply ((hx.image_unit m).pow n).mul_left_inj.mp
  rw [image m hp,hm,← e,← e,← map_pow,← map_mul,hp]

end LineChart

namespace LineCover

theorem restrictions {x : U} {y : V} {z : W} {f g : K[X]}
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) (co : IsCoprime f g.reverse)
    (hx : LineChart x f) (hy : LineChart y g) (hw : LineChart z (X * f * g.reverse)) :
    ∃ (l : U →ₐ[K] W) (r : V →ₐ[K] W), l x = z ∧ z * r y = 1 ∧ LineCover l r := by
  have u := hw.unit
  rw [map_mul,map_mul,aeval_X,IsUnit.mul_iff,IsUnit.mul_iff] at u
  obtain ⟨t,h⟩ := isUnit_iff_exists_inv.mp u.1.1
  have v : IsUnit (aeval t g) := by
    have a := u.2
    rw [reverse,reflect_eval h g le_rfl] at a
    exact isUnit_of_mul_isUnit_left a
  obtain ⟨l,hl,_⟩ := hx.extension u.1.2
  obtain ⟨r,hr,_⟩ := hy.extension v
  refine ⟨l,r,hl,by rw [hr,h],x,y,f,g,hf,hg,co,by rw [hl,hr,h],hx,hy,?_⟩
  rwa [hl]


theorem of_localizations [Algebra K[X] U] [IsScalarTower K K[X] U] [Algebra K[X] V]
    [IsScalarTower K K[X] V] [Algebra K[X] W] [IsScalarTower K K[X] W]
    (l : U →ₐ[K] W) (r : V →ₐ[K] W) (f g : K[X]) [IsLocalization.Away f U]
    [IsLocalization.Away g V] [IsLocalization.Away (X * f * g.reverse) W]
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) (co : IsCoprime f g.reverse)
    (hl : l (algebraMap K[X] U X) = algebraMap K[X] W X)
    (hr : algebraMap K[X] W X * r (algebraMap K[X] V X) = 1) : LineCover l r := by
  refine ⟨_,_,f,g,hf,hg,co,?_,LineChart.of_localization U f,LineChart.of_localization V g,?_⟩
  · rw [hl,hr]
  rw [hl]
  exact LineChart.of_localization W _

theorem standard (f g : K[X]) (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (co : IsCoprime f g.reverse) :
    ∃ (l : Localization.Away f →ₐ[K] Localization.Away (X * f * g.reverse))
      (r : Localization.Away g →ₐ[K] Localization.Away (X * f * g.reverse)),
      l (algebraMap K[X] _ X) = algebraMap K[X] _ X ∧
      algebraMap K[X] _ X * r (algebraMap K[X] _ X) = 1 ∧ LineCover l r :=
  restrictions hf hg co (LineChart.of_localization (Localization.Away f) f)
    (LineChart.of_localization (Localization.Away g) g)
    (LineChart.of_localization (Localization.Away (X * f * g.reverse)) _)

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
