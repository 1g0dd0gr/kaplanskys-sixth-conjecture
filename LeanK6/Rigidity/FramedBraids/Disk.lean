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

public import LeanK6.Rigidity.FramedBraids.Lifts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The normalized clockwise square lies in the punctured closed unit disk. On that disk
taking the mth power raises each based loop to its mth power.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Curve.Arc
open LeanK6.PeriodMaps.Sphere.Geo
open PointCollisions Latitude.Ramification
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval

def Rim := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}
instance : TopologicalSpace Rim := inferInstanceAs (TopologicalSpace {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1})

def unit : Rim := ⟨1,one_ne_zero,le_of_eq norm_one⟩
def power (m : ℕ) (z : Rim) : Rim :=
  ⟨z.val^m,pow_ne_zero _ z.property.1,by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z.property.2⟩
def pair (u : Rim × Rim) : Rim :=
  ⟨u.1.val * u.2.val,mul_ne_zero u.1.property.1 u.2.property.1,
    by rw [norm_mul]; exact mul_le_one₀ u.1.property.2 (norm_nonneg _) u.2.property.2⟩

theorem power_cont (m : ℕ) : Continuous (power m) :=
  (continuous_subtype_val.pow m).subtype_mk _

theorem pair_cont : Continuous pair :=
  (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _

theorem power_one (m : ℕ) : power m unit = unit := Subtype.ext (one_pow _)
theorem pair_left (z) : pair (unit,z) = z := Subtype.ext (one_mul _)
theorem pair_right (z) : pair (z,unit) = z := Subtype.ext (mul_one _)

theorem pair_loop (p q : Path unit unit) :
    aim pair_cont (pair_left unit) (loop (p.prod q)) = loop p * loop q := by
  let h := (aim pair_cont (pair_left unit)).comp (PathClasses.prod unit unit).toMonoidHom
  have hp : h (loop p,1) = loop p := by
    change aim pair_cont (pair_left unit) (loop (p.prod (Path.refl unit))) = _
    rw [aim_loop]
    congr 1
    exact Path.ext (funext fun t => pair_right (p t))
  have hq : h (1,loop q) = loop q := by
    change aim pair_cont (pair_left unit) (loop ((Path.refl unit).prod q)) = _
    rw [aim_loop]
    congr 1
    exact Path.ext (funext fun t => pair_left (q t))
  change h (loop p,loop q) = _
  rw [show (loop p,loop q) = (loop p,(1 : FundamentalGroup Rim unit)) *
    ((1 : FundamentalGroup Rim unit),loop q) from by simp,map_mul,hp,hq]

theorem power_loop (m : ℕ) (p : Path unit unit) :
    aim (power_cont m) (power_one m) (loop p) = loop p ^ m := by
  induction m with
  | zero =>
    rw [aim_loop,pow_zero,← PathClasses.refl]
    congr 1
  | succ d ih =>
    rw [pow_succ,← ih,aim_loop,aim_loop,← pair_loop,aim_loop]
    congr 1

theorem box (s : Scale) (u : I) :
    |(s.square u).val.re| ≤ s.r ∧ |(s.square u).val.im| ≤ s.r := by
  have h := Set.mem_range_self (f:=s.square) u
  rw [Scale.square,Path.trans_range,Path.trans_range,Path.trans_range] at h
  rcases h with (⟨v,h⟩|⟨v,h⟩)|(⟨v,h⟩|⟨v,h⟩)
  · rw [Scale.square,h.symm]
    exact ⟨s.slope_le v,(abs_of_pos s.pos).le⟩
  · rw [Scale.square,h.symm]
    exact ⟨(abs_neg s.r).trans_le (abs_of_pos s.pos).le,s.slope_le v⟩
  · rw [Scale.square,h.symm]
    exact ⟨(abs_neg _).trans_le (s.slope_le v),(abs_neg s.r).trans_le (abs_of_pos s.pos).le⟩
  · rw [Scale.square,h.symm]
    exact ⟨(abs_of_pos s.pos).le,(abs_neg _).trans_le (s.slope_le v)⟩

theorem bound_corner (s : Scale) (u : I) : ‖(s.square u).val‖ ≤ ‖s.a.val‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,← sq,← sq,← sq,← sq]
  have aux {x : ℝ} (h : |x| ≤ s.r) : x^2 ≤ s.r^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) s.pos.le).mpr h
  exact add_le_add (aux (box s u).1) (aux (box s u).2)

def boundary : Path unit unit where
  toFun u := ⟨(scale.square.symm u).val / scale.a.val,
    div_ne_zero (scale.square.symm u).property.2.2 scale.a.property.2.2,by
      rw [norm_div,div_le_one (norm_pos_iff.mpr scale.a.property.2.2)]
      exact bound_corner scale (unitInterval.symm u)⟩
  source' := Subtype.ext (by
    change (scale.square.symm 0).val / scale.a.val = (1:ℂ)
    rw [scale.square.symm.source,div_self scale.a.property.2.2])
  target' := Subtype.ext (by
    change (scale.square.symm 1).val / scale.a.val = (1:ℂ)
    rw [scale.square.symm.target,div_self scale.a.property.2.2])
  continuous_toFun := (scale.square.symm.continuous.subtype_val.div_const _).subtype_mk _

theorem bound_image (u : Rim) : |(scale.a.val * u.val).re| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply mul_le_one₀ _ (norm_nonneg _) u.property.2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(1/2 : ℝ)| + |1/2| ≤ 1
  norm_num

def param (z : Rim) : Band :=
  ⟨scale.a.val * z.val,(abs_le.mp (bound_image z)).1,(abs_le.mp (bound_image z)).2,
    mul_ne_zero scale.a.property.2.2 z.property.1⟩

theorem param_cont : Continuous param :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem initial : param unit = scale.a := Subtype.ext (mul_one _)

def tour (m : ℕ) : Path unit unit :=
  (boundary.map (power_cont m)).cast (power_one m).symm (power_one m).symm

def wind (m : ℕ) : Path scale.a scale.a :=
  ((tour m).map param_cont).cast initial.symm initial.symm

theorem usual : (boundary.map param_cont).cast initial.symm initial.symm = scale.square.symm := by
  apply Path.ext
  funext u
  apply Subtype.ext
  change scale.a.val * ((scale.square.symm u).val / scale.a.val) = _
  rw [mul_comm,div_mul_cancel₀ _ scale.a.property.2.2]

theorem winds (m : ℕ) : loop (wind m) = loop scale.square.symm ^ m := by
  have e := power_loop m boundary
  rw [aim_loop] at e
  change loop (tour m) = _ at e
  rw [wind,← aim_loop param_cont initial,e,map_pow,aim_loop,usual]

end Curve.Arc
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
