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

public import LeanK6.ColoredSpheres.Cabling.Winding
public import LeanK6.Rigidity.SphereActions.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. The braids of the marks act on the finite cover of the moduli of
stable spheres. A crossing of the marks i and j multiplies the root w i j by
a fixed root of -1, and the marks are relabelled by the permutation of the
braid. A pure braid multiplies w i j by the root of unity given by its
winding number modulo r, so the r-th powers of the full twists act
trivially. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

/-- Multiplication on the Riemann sphere. -/
def scale (c : ℂˣ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.mulLeft₀ (c : ℂ) c.ne_zero).onePointCongr

@[simp] theorem scale_coe (c : ℂˣ) (z : ℂ) : scale c (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ) :=
  rfl

@[simp] theorem scale_infty (c : ℂˣ) : scale c OnePoint.infty = OnePoint.infty := rfl

theorem scale_one (x : OnePoint ℂ) : scale 1 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [scale_coe,Units.val_one,one_mul]

theorem scale_mul (c d : ℂˣ) (x : OnePoint ℂ) : scale (c*d) x = scale c (scale d x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [scale_coe,scale_coe,scale_coe,Units.val_mul,mul_assoc]

variable {m : ℕ}

/-- Crossings of the marks i and j, in either order. -/
def total (x : Pairing m) (i j : Fin m) : ℤ := x i j + x j i

theorem total_symm (x : Pairing m) (i j : Fin m) : total x i j = total x j i := add_comm _ _

variable (r : ℕ)

/-- A root of -1. -/
def turn : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)

theorem turn_pow [NeZero r] : ((turn r : ℂˣ) : ℂ) ^ r = -1 := by
  rw [turn,Units.val_mk0,← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne r)),
    Complex.exp_pi_mul_I]

abbrev Labels (m : ℕ) := Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m)

/-- Labelled turns act on the ratios of the roots. -/
def moveRatio (g : Labels m) (y : Ratios m) : Ratios m := fun i j k =>
  scale (turn r ^ total g.left.toAdd i j * (turn r ^ total g.left.toAdd i k)⁻¹)
    (y (g.right⁻¹ i) (g.right⁻¹ j) (g.right⁻¹ k))

theorem moveRatio_one (y : Ratios m) : moveRatio r (1 : Labels m) y = y := by
  funext i j k
  change scale (turn r ^ (0+0 : ℤ) * (turn r ^ (0+0 : ℤ))⁻¹) (y i j k) = _
  rw [mul_inv_cancel,scale_one]

theorem moveRatio_mul (g h : Labels m) (y : Ratios m) :
    moveRatio r (g*h) y = moveRatio r g (moveRatio r h y) := by
  funext i j k
  have e (a : Fin m) : (g*h).right⁻¹ a = h.right⁻¹ (g.right⁻¹ a) := right_inv_mul g h a
  have t (a b : Fin m) : total (g*h).left.toAdd a b =
      total g.left.toAdd a b + total h.left.toAdd (g.right⁻¹ a) (g.right⁻¹ b) := by
    rw [total,left_mul,left_mul,total,total]
    ring
  change scale _ _ = scale _ (scale _ _)
  rw [← scale_mul,e,e,e,t,t,zpow_add,zpow_add]
  congr 2
  rw [mul_inv]
  exact mul_mul_mul_comm _ _ _ _

theorem moveRatio_continuous (g : Labels m) : Continuous (moveRatio r g) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
  exact (scale _).continuous.comp (by fun_prop)

/-- The number of crossings of two marks is even exactly when they keep
their order. -/
def Honest (g : Labels m) : Prop :=
  ∀ i j, i < j → (Even (total g.left.toAdd i j) ↔ g.right⁻¹ i < g.right⁻¹ j)

theorem Honest.symm {g : Labels m} (h : Honest g) {i j : Fin m} (hij : i ≠ j) :
    Even (total g.left.toAdd i j) ↔ (i < j ↔ g.right⁻¹ i < g.right⁻¹ j) := by
  rcases lt_or_gt_of_ne hij with e | e
  · rw [h i j e]
    exact (iff_true_left e).symm
  · rw [total_symm,h j i e]
    have ne : g.right⁻¹ i ≠ g.right⁻¹ j := fun q => hij (g.right⁻¹.injective q)
    constructor
    · intro q
      exact ⟨fun a => absurd a e.asymm,fun a => absurd a q.asymm⟩
    · intro q
      have n : ¬ g.right⁻¹ i < g.right⁻¹ j := fun a => e.asymm (q.mpr a)
      exact lt_of_le_of_ne (not_lt.mp n) ne.symm

theorem honest_one : Honest (1 : Labels m) := fun i j h => by
  change Even (0+0 : ℤ) ↔ i < j
  simp [h]

theorem Honest.mul {g h : Labels m} (hg : Honest g) (hh : Honest h) : Honest (g*h) := by
  intro i j hij
  have ne : g.right⁻¹ i ≠ g.right⁻¹ j := fun q => hij.ne (g.right⁻¹.injective q)
  have t : total (g*h).left.toAdd i j =
      total g.left.toAdd i j + total h.left.toAdd (g.right⁻¹ i) (g.right⁻¹ j) := by
    rw [total,left_mul,left_mul,total,total]
    ring
  rw [t,Int.even_add,hg i j hij,hh.symm ne,right_inv_mul,right_inv_mul]
  tauto

theorem Honest.inv {g : Labels m} (hg : Honest g) : Honest g⁻¹ := by
  intro i j hij
  have ne : g.right i ≠ g.right j := fun q => hij.ne (g.right.injective q)
  have t : total (g⁻¹).left.toAdd i j = -total g.left.toAdd (g.right i) (g.right j) := by
    have e (a b : Fin m) : (g⁻¹).left.toAdd a b = -g.left.toAdd (g.right a) (g.right b) := by
      rw [SemidirectProduct.inv_left]
      change -g.left.toAdd ((g.right⁻¹)⁻¹ a) ((g.right⁻¹)⁻¹ b) = _
      rw [inv_inv]
    rw [total,e,e,total]
    ring
  rw [t,even_neg,hg.symm ne,SemidirectProduct.inv_right,inv_inv]
  have a : g.right⁻¹ (g.right i) = i := g.right.symm_apply_apply i
  have b : g.right⁻¹ (g.right j) = j := g.right.symm_apply_apply j
  rw [a,b]
  exact iff_true_right hij

theorem honest_crossing (n : ℕ) : Honest (crossing m n) := by
  by_cases hn : n+1 < m
  · intro i j hij
    have hij' : i.val < j.val := hij
    rw [total,crossing_left hn,crossing_left hn,Fin.lt_def,crossing_inv hn,crossing_inv hn]
    unfold pass jump
    by_cases h : i.val = n ∧ j.val = n+1
    · obtain ⟨a,b⟩ := h
      simp [a,b]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
      constructor
      · intro _
        split_ifs <;> omega
      · intro _
        exact ⟨0,rfl⟩
  · rw [show crossing m n = 1 by rw [crossing,dite_eq_right hn]]
    exact honest_one

theorem honest_windings (b : Disk m) : Honest (windings m b) := by
  induction b using disk_induction with
  | one => rw [map_one]; exact honest_one
  | atom i => rw [windings_gen]; exact honest_crossing i
  | inv g ih => rw [map_inv]; exact ih.inv
  | mul g h ih ik => rw [map_mul]; exact ih.mul ik

theorem Roots.pow_root [NeZero r] (u : Roots m r) (hm : NeZero m) (a b : Fin m) :
    u.w a b ^ r = if a ≤ b then u.mark b - u.mark a else u.mark a - u.mark b := by
  split_ifs with h
  · exact (u.mark_sub h).symm
  · rw [u.symm a b]
    exact (u.mark_sub (not_le.mp h).le).symm

theorem turn_zpow [NeZero r] (n : ℤ) : (((turn r ^ n : ℂˣ) : ℂ)) ^ r = if Even n then 1 else -1 := by
  have e : ((turn r ^ n : ℂˣ) : ℂ) ^ r = ((-1 : ℂ)) ^ n := by
    rw [← turn_pow r,Units.val_zpow_eq_zpow_val,← zpow_natCast,← zpow_natCast,← zpow_mul,
      ← zpow_mul,mul_comm]
  rw [e]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.mp h).neg_one_zpow

/-- The roots of the relabelled marks. -/
def Roots.move [NeZero r] (u : Roots m r) (g : Labels m) (hg : Honest g) : Roots m r where
  w i j := ((turn r ^ total g.left.toAdd i j : ℂˣ) : ℂ) * u.w (g.right⁻¹ i) (g.right⁻¹ j)
  symm i j := by rw [total_symm,u.symm]
  diag i := by rw [u.diag,mul_zero]
  ne i j h := mul_ne_zero (Units.ne_zero _) (u.ne _ _ fun e => h (g.right⁻¹.injective e))
  add i k j hik hkj := by
    have hm : NeZero m := ⟨(Nat.zero_le _).trans_lt i.isLt |>.ne'⟩
    have key (a b : Fin m) (h : a ≤ b) :
        (((turn r ^ total g.left.toAdd a b : ℂˣ) : ℂ) * u.w (g.right⁻¹ a) (g.right⁻¹ b)) ^ r =
          u.mark (g.right⁻¹ b) - u.mark (g.right⁻¹ a) := by
      rcases h.eq_or_lt with rfl | h
      · rw [u.diag,mul_zero,zero_pow (NeZero.ne r),sub_self]
      rw [mul_pow,turn_zpow,u.pow_root r hm]
      have ne : g.right⁻¹ a ≠ g.right⁻¹ b := fun q => h.ne (g.right⁻¹.injective q)
      by_cases e : g.right⁻¹ a < g.right⁻¹ b
      · rw [ite_eq_left ((hg a b h).mpr e),ite_eq_left e.le,one_mul]
      · rw [ite_eq_right (fun q => e ((hg a b h).mp q)),
          ite_eq_right (fun q => e (lt_of_le_of_ne q ne))]
        ring
    rw [key i k hik,key k j hkj,key i j (hik.trans hkj)]
    ring

theorem Roots.move_ratio [NeZero r] (u : Roots m r) (g : Labels m) (hg : Honest g) :
    (u.move r g hg).ratio = moveRatio r g u.ratio := by
  funext i j k
  change ((_ / _ : ℂ) : OnePoint ℂ) = scale _ ((_ / _ : ℂ) : OnePoint ℂ)
  rw [scale_coe,Units.val_mul,Units.val_inv_eq_inv_val,← div_eq_mul_inv]
  exact congrArg _ (mul_div_mul_comm _ _ _ _)

theorem moveRatio_stable [NeZero r] {g : Labels m} (hg : Honest g) {y : Ratios m}
    (hy : y ∈ stable m r) : moveRatio r g y ∈ stable m r := by
  refine map_mem_closure (moveRatio_continuous r g) hy ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨u.move r g hg,u.move_ratio r g hg⟩

/-- Braids act on the stable spheres. -/
instance braidAction [NeZero r] : MulAction (Disk m) (Stable m r) where
  smul b y := ⟨moveRatio r (windings m b) y.val,moveRatio_stable r (honest_windings b) y.property⟩
  one_smul y := Subtype.ext (by
    change moveRatio r (windings m 1) y.val = y.val
    rw [map_one,moveRatio_one])
  mul_smul b c y := Subtype.ext (by
    change moveRatio r (windings m (b*c)) y.val = moveRatio r _ (moveRatio r _ y.val)
    rw [map_mul,moveRatio_mul])

variable {r}

theorem braid_val [NeZero r] (b : Disk m) (y : Stable m r) :
    (b • y).val = moveRatio r (windings m b) y.val := rfl

instance [NeZero r] : ContinuousConstSMul (Disk m) (Stable m r) where
  continuous_const_smul b := Continuous.subtype_mk
    ((moveRatio_continuous r (windings m b)).comp continuous_subtypeVal) _

/-- The r-th power of a pure braid does not move the stable spheres. -/
theorem pure_power [NeZero r] {b : Disk m} (hb : b ∈ ordered m) (y : Stable m r) :
    b ^ r • y = y := by
  apply Subtype.ext
  rw [braid_val]
  have hr : (windings m (b^r)).right = 1 := ordered_right ((ordered m).pow_mem hb r)
  have t (i j : Fin m) : ∃ n : ℤ, total (windings m (b^r)).left.toAdd i j = r * (n+n) := by
    have ev : ∀ i j, Even (total (windings m b).left.toAdd i j) := by
      intro i j
      by_cases e : i = j
      · subst e
        exact ⟨_,rfl⟩
      · rw [(honest_windings b).symm e,ordered_right hb]
        exact Iff.rfl
    obtain ⟨n,hn⟩ := ev i j
    refine ⟨n,?_⟩
    have p : (wind m ⟨b,hb⟩) ^ r = wind m ⟨b^r,(ordered m).pow_mem hb r⟩ := (map_pow _ _ _).symm
    have q (i j : Fin m) : (windings m (b^r)).left.toAdd i j = r * (windings m b).left.toAdd i j := by
      change (wind m ⟨b^r,(ordered m).pow_mem hb r⟩).toAdd i j = _
      rw [← p,toAdd_pow,Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul]
      rfl
    rw [total,q,q,← mul_add]
    exact congrArg _ hn
  have one (i j : Fin m) : turn r ^ total (windings m (b^r)).left.toAdd i j = 1 := by
    obtain ⟨n,hn⟩ := t i j
    apply Units.ext
    rw [hn,mul_comm,zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,turn_zpow,
      ite_eq_left ⟨n,rfl⟩,Units.val_one]
  funext i j k
  change scale _ (y.val _ _ _) = _
  rw [one,one,inv_one,mul_one,scale_one,hr]
  rfl

end LeanK6.PeriodMaps.Spheres
end
