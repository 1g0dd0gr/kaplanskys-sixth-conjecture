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

public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveRepresentative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

namespace Punctured

variable {m : ℕ}

def displacement (x : Ordered (m+1)) (i : Fin m) : ℂ :=
  center x i.succ - center x 0

def point (x : Ordered (m+1)) (i : Fin m) : ℂ :=
  tangent x 0 / displacement x i

def needle (x : Ordered (m+1)) (i : Fin m) : ℂ :=
  -tangent x 0 * tangent x i.succ / displacement x i ^ 2

theorem displacement_ne (x : Ordered (m+1)) (i : Fin m) : displacement x i ≠ 0 :=
  sub_ne_zero.mpr (Function.Injective.ne x.1.property (Fin.succ_ne_zero i))

theorem point_ne (x : Ordered (m+1)) (i : Fin m) : point x i ≠ 0 :=
  div_ne_zero (tangent_ne x 0) (displacement_ne x i)

theorem needle_ne (x : Ordered (m+1)) (i : Fin m) : needle x i ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (tangent_ne x 0)) (tangent_ne x _))
    (pow_ne_zero _ (displacement_ne x _))

theorem point_injective (x : Ordered (m+1)) : Function.Injective (point x) := by
  intro i j h
  have e := (div_eq_div_iff (displacement_ne x i) (displacement_ne x j)).mp h
  exact Fin.succ_injective _ (x.1.property (sub_left_inj.mp
    (mul_left_cancel₀ (tangent_ne x 0) e).symm))

@[fun_prop]
theorem displacement_cont (i : Fin m) : Continuous (fun x => displacement x i) :=
  (continuous_center _).sub (continuous_center _)

@[fun_prop]
theorem point_cont (i : Fin m) : Continuous (fun x => point x i) :=
  (continuous_tangent _).div (displacement_cont i) (fun x => displacement_ne x i)

@[fun_prop]
theorem needle_cont (i : Fin m) : Continuous (fun x => needle x i) :=
  ((continuous_tangent _).neg.mul (continuous_tangent _)).div ((displacement_cont i).pow 2)
    (fun x => pow_ne_zero _ (displacement_ne x i))

def puncture (m : ℕ) : C(Ordered (m+1),Ordered m) where
  toFun x := (⟨point x,point_injective x⟩,fun i => ⟨needle x i,needle_ne _ _⟩)
  continuous_toFun :=
    ((continuous_pi point_cont).subtype_mk _).prodMk
      (continuous_pi fun i => (needle_cont i).subtype_mk _)

theorem center_puncture (x : Ordered (m+1)) (i : Fin m) :
    center (puncture m x) i = point x i := rfl

theorem tangent_puncture (x : Ordered (m+1)) (i : Fin m) :
    tangent (puncture m x) i = needle x i := rfl

def column (x : Ordered m) : Fin (m+1) → Vec :=
  Fin.cases (1,0) fun i => (center x i,1)

def coefficient (x : Ordered m) : Fin (m+1) → ℂ :=
  Fin.cases 1 fun i => -tangent x i

theorem column_ne (x : Ordered m) : ∀ i, column x i ≠ 0 := by
  intro i
  cases i using Fin.cases with
  | zero => exact fun h => one_ne_zero (congrArg Prod.fst h)
  | succ i => exact fun h => one_ne_zero (congrArg Prod.snd h)

theorem column_wedge_ne (x : Ordered m) : ∀ i j, i ≠ j → wedge (column x i) (column x j) ≠ 0 := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · simp [column,wedge]
  · simp [column,wedge]
  · rename_i i j
    simpa [column,wedge,sub_eq_zero] using! (show center x i ≠ center x j from
      Function.Injective.ne x.1.property (fun e => hij (congrArg Fin.succ e)))

theorem coefficient_ne (x : Ordered m) : ∀ i, coefficient x i ≠ 0 := by
  intro i
  cases i using Fin.cases with
  | zero => exact one_ne_zero
  | succ i => exact neg_ne_zero.mpr (tangent_ne _ _)

def insert (x : Ordered m) : HomFrames (m+1) :=
  (⟨column x,column_ne x,column_wedge_ne x⟩,fun i => ⟨coefficient x i,coefficient_ne _ _⟩)

theorem insert_cont : Continuous (insert (m := m)) := by
  refine ((continuous_pi fun i => ?_).subtype_mk _).prodMk
    (continuous_pi fun i => Continuous.subtype_mk ?_ _)
  · cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact (continuous_center i).prodMk continuous_const
  · cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact (continuous_tangent i).neg

def restore (m : ℕ) : C(Ordered m,Homogeneous (m+1)) where
  toFun x := Quotient.mk _ (insert x)
  continuous_toFun := (@isQuotientMap_quotient_mk' _ _ (homogeneousSetoid (m+1))).continuous.comp
    insert_cont

def mobius (x : Ordered (m+1)) : Fractional :=
  ⟨0,tangent x 0,1,-center x 0⟩

theorem mobius_det (x : Ordered (m+1)) : (mobius x).det = -tangent x 0 := by
  simp [mobius,Fractional.det]

def rescale (x : Ordered (m+1)) : Fin (m+1) → ℂˣ :=
  Fin.cases (Units.mk0 (tangent x 0) (tangent_ne x 0))⁻¹
    (fun i => (Units.mk0 (displacement x i) (displacement_ne x i))⁻¹)

theorem restore_puncture (x : Ordered (m+1)) :
    restore m (puncture m x) = affine (m+1) x := by
  symm
  apply Quotient.sound
  refine ⟨mobius x,by rw [mobius_det]; exact neg_ne_zero.mpr (tangent_ne _ _),rescale x,?_,?_⟩
  · intro i
    rw [V_ofAffine]
    change column (puncture m x) i =
      (rescale x i).val • (mobius x).linear (center x i,1)
    cases i using Fin.cases with
    | zero =>
      simp [column,rescale,mobius,Fractional.linear,inv_mul_cancel₀ (tangent_ne x 0)]
    | succ i =>
      apply Prod.ext
      · change point x i = (displacement x i)⁻¹ * (0 * center x i.succ + tangent x 0 * 1)
        rw [point,zero_mul,zero_add,mul_one,div_eq_inv_mul]
      · change 1 = (displacement x i)⁻¹ * (1 * center x i.succ + -center x 0 * 1)
        rw [one_mul,mul_one,← sub_eq_add_neg]
        exact (inv_mul_cancel₀ (displacement_ne x i)).symm
  · intro i
    rw [density_ofAffine,mobius_det]
    change coefficient (puncture m x) i = (rescale x i).val^2 * -tangent x 0 * -tangent x i
    cases i using Fin.cases with
    | zero =>
      change 1 = (tangent x 0)⁻¹^2 * -tangent x 0 * -tangent x 0
      field_simp [tangent_ne x 0]
    | succ i =>
      change -needle x i = (displacement x i)⁻¹^2 * -tangent x 0 * -tangent x i.succ
      rw [needle,div_eq_mul_inv,inv_pow]
      ring

theorem restore_null {x : Ordered (m+1)} (a : Path x x)
    (h : (a.map (puncture m).continuous).Homotopic (Path.refl _)) :
    (a.map (affine (m+1)).continuous).Homotopic (Path.refl _) := by
  have r := (h.map (restore m)).pathCast (restore_puncture x).symm (restore_puncture x).symm
  convert r using 1
  · exact Path.ext (funext fun t => (restore_puncture (a t)).symm)
  · exact Path.ext (funext fun _ => (restore_puncture x).symm)

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
