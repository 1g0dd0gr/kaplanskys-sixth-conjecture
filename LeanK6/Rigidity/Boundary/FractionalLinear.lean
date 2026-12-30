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

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 3200

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift.FractionalLinear

open Projectivization
open scoped LinearAlgebra.Projectivization

abbrev Line := ℙ ℝ (ℝ × ℝ)

def finite (x : ℝ) : Line :=
  mk ℝ (x, 1) (fun e => one_ne_zero (congrArg Prod.snd e))

def infinity : Line :=
  mk ℝ (1, 0) (fun e => one_ne_zero (congrArg Prod.fst e))

def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

def sign (p q r : ℝ × ℝ) : ℝ := cross p q * cross q r * cross r p

def cyclic (p q r : Line) : Prop := 0 < sign p.rep q.rep r.rep

theorem cyclic_mk (p q r : ℝ × ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    cyclic (mk ℝ p hp) (mk ℝ q hq) (mk ℝ r hr) ↔ 0 < sign p q r := by
  obtain ⟨x,hx⟩ := exists_smul_eq_mk_rep ℝ p hp
  obtain ⟨y,hy⟩ := exists_smul_eq_mk_rep ℝ q hq
  obtain ⟨z,hz⟩ := exists_smul_eq_mk_rep ℝ r hr
  have e : sign (x • p) (y • q) (z • r) =
      (((x : ℝ) * y * z)^2) * sign p q r := by
    simp only [sign,cross,Units.smul_def,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [cyclic,← hx,← hy,← hz,e]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero
    (mul_ne_zero (mul_ne_zero x.ne_zero y.ne_zero) z.ne_zero))

theorem before (x y : ℝ) : cyclic (finite x) (finite y) infinity ↔ x < y := by
  rw [finite,finite,infinity,cyclic_mk]
  simp only [sign,cross,mul_zero,zero_mul,one_mul,mul_one,zero_sub,sub_zero]
  simp

theorem increasing {x y z : ℝ} (xy : x < y) (yz : y < z) :
    cyclic (finite x) (finite y) (finite z) := by
  rw [finite,finite,finite,cyclic_mk]
  simp only [sign,cross,one_mul,mul_one]
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr xy) (sub_neg.mpr yz))
    (sub_pos.mpr (xy.trans yz))

theorem rotate (p q r : Line) : cyclic p q r ↔ cyclic r p q := by
  unfold cyclic sign
  rw [mul_comm,← mul_assoc]

variable {t : ℝ} (ht : t < 1)

def linear : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((1 - t) * p.2, p.2 - p.1)
  invFun p := (p.1 / (1-t) - p.2, p.1 / (1-t))
  left_inv p := by
    have h := (sub_pos.mpr ht).ne'
    simp only [mul_div_cancel_left₀ _ h,sub_sub_cancel]
  right_inv p := by
    have h := (sub_pos.mpr ht).ne'
    simp only [mul_div_cancel₀ _ h,sub_sub_cancel]
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add]
    exact Prod.ext rfl (by simp; ring)
  map_smul' c p := by
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact Prod.ext (by simp; ring) (by simp; ring)

def start : Equiv.Perm Line := MulAction.toPerm (linear ht)

theorem start_mk (p : ℝ × ℝ) (hp : p ≠ 0) :
    start ht (mk ℝ p hp) = mk ℝ (linear ht p) (map_zero (linear ht) ▸ (linear ht).injective.ne hp) := rfl

theorem area (p q : ℝ × ℝ) :
    cross (linear ht p) (linear ht q) = (1-t) * cross p q := by
  change (1-t)*p.2 * (q.2-q.1) - (p.2-p.1) * ((1-t)*q.2) = _
  unfold cross
  ring

theorem orientation (p q r : Line) :
    cyclic (start ht p) (start ht q) (start ht r) ↔ cyclic p q r := by
  induction p using Projectivization.ind with | h p hp =>
    induction q using Projectivization.ind with | h q hq =>
      induction r using Projectivization.ind with | h r hr =>
        rw [start_mk,start_mk,start_mk,cyclic_mk,cyclic_mk]
        have e : sign (linear ht p) (linear ht q) (linear ht r) = (1-t)^3 * sign p q r := by
          rw [sign,area,area,area,sign]
          ring
        rw [e]
        exact mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr ht) _)

theorem start_infty : start ht infinity = finite 0 := by
  rw [infinity,start_mk,finite,mk_eq_mk_iff']
  exact ⟨-1,by simp [linear]⟩

theorem start_pole : start ht (finite 1) = infinity := by
  rw [finite,start_mk,infinity,mk_eq_mk_iff']
  exact ⟨1-t,by simp [linear]⟩

theorem start_finite (x : ℝ) (hx : x < 1) :
    start ht (finite x) = finite ((1-t)/(1-x)) := by
  rw [finite,start_mk,finite,mk_eq_mk_iff']
  exact ⟨1-x,by simp [linear,mul_div_cancel₀ _ (sub_pos.mpr hx).ne']⟩

theorem start_zero : start ht (finite 0) = finite (1-t) := by
  simpa using start_finite ht 0 zero_lt_one

theorem start_mark : start ht (finite t) = finite 1 := by
  simpa [(sub_pos.mpr ht).ne'] using start_finite ht t ht

theorem ordered {x y z : Line} {p q : ℝ} (hx : start ht x = finite p)
    (hy : start ht y = finite q) (hz : start ht z = infinity)
    (h : cyclic x y z) : p < q := by
  have c := (orientation ht x y z).mpr h
  rw [hx,hy,hz] at c
  exact (before p q).mp c

theorem four_marks :
    start ht (finite 0) = finite (1-t) ∧
    start ht (finite t) = finite 1 ∧
    start ht (finite 1) = infinity ∧
    start ht infinity = finite 0 :=
  ⟨start_zero ht,start_mark ht,start_pole ht,start_infty ht⟩

theorem five_marks {u v w : ℝ} (hv : u < v) (hw : v < 1) (eq : 1-v = w*(1-u)) :
    start hw (finite 0) = finite (1-v) ∧
    start hw (finite u) = finite w ∧
    start hw (finite v) = finite 1 ∧
    start hw (finite 1) = infinity ∧
    start hw infinity = finite 0 := by
  refine ⟨start_zero hw,?_,start_mark hw,start_pole hw,start_infty hw⟩
  rw [start_finite hw u (hv.trans hw),eq,mul_div_cancel_right₀ _ (sub_pos.mpr (hv.trans hw)).ne']

theorem four (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < 1-t ∧ 1-t < 1 := by
  obtain ⟨a,b,c,e⟩ := four_marks ht₁
  exact ⟨ordered ht₁ e a c ((rotate _ _ _).mp ((before 0 1).mpr zero_lt_one)),
    ordered ht₁ a b c (increasing ht₀ ht₁)⟩

theorem five {u v w : ℝ} (hu : 0 < u) (hv : u < v) (hw : v < 1) (eq : 1-v = w*(1-u)) :
    0 < 1-v ∧ 1-v < w ∧ w < 1 := by
  obtain ⟨a,b,c,d,e⟩ := five_marks hv hw eq
  exact ⟨ordered hw e a d ((rotate _ _ _).mp ((before 0 1).mpr zero_lt_one)),
    ordered hw a b d (increasing hu (hv.trans hw)), ordered hw b c d (increasing hv hw)⟩

end LeanK6.Divisibility.BoundaryRigidity.RealLift.FractionalLinear
end

