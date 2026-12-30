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

public import LeanK6.Rigidity.SphereActions.Open
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

set_option autoImplicit false

/-! §4.1. A braid b labels an open sphere u when the roots of the sphere
b⁻¹ • u are the principal ones. Every open sphere has labels, the labels are
transported along open spheres, and two labels differ by a braid which acts
trivially on all spheres. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

variable {m r : ℕ}

section Total

theorem total_mul (x y : Labels m) (a b : Fin m) : total (x*y).left.toAdd a b =
    total x.left.toAdd a b + total y.left.toAdd (x.right⁻¹ a) (x.right⁻¹ b) := by
  rw [total,left_mul,left_mul,total,total]
  ring

theorem total_inv (x : Labels m) (a b : Fin m) : total (x⁻¹).left.toAdd a b =
    -total x.left.toAdd (x.right a) (x.right b) := by
  have h := total_mul x x⁻¹ (x.right a) (x.right b)
  rw [mul_inv_cancel] at h
  have e (a : Fin m) : x.right⁻¹ (x.right a) = a := x.right.symm_apply_apply a
  rw [e,e] at h
  have z : total (1 : Labels m).left.toAdd (x.right a) (x.right b) = 0 := rfl
  rw [z] at h
  linarith

/-- In the positive lift of a permutation every inverted pair crosses once. -/
theorem total_positive (σ : Perm m) (a b : Fin m) (h : a ≠ b) :
    total (windings m (positive σ)).left.toAdd a b =
      if (σ⁻¹ a < σ⁻¹ b ↔ a < b) then 0 else 1 := by
  induction hlen : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    subst n
    by_cases hd : ∃ e, desc σ e
    · obtain ⟨e,he⟩ := hd
      have hτ : (σ*e.s) e.l < (σ*e.s) e.r := by
        rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e.s_l,e.s_r]
        exact he
      rw [positive.rule _ e he,map_mul,total_mul,ih _ (drop _ _ he) _ rfl,windings_right,
        positions_positive,windings_gen]
      generalize hp : (σ*e.s)⁻¹ a = p
      generalize hq : (σ*e.s)⁻¹ b = q
      have ap : a = (σ*e.s) p := by rw [← hp]; exact ((σ*e.s).apply_symm_apply a).symm
      have bq : b = (σ*e.s) q := by rw [← hq]; exact ((σ*e.s).apply_symm_apply b).symm
      have sp : σ⁻¹ a = e.s p := by
        rw [ap,Equiv.Perm.mul_apply]
        exact σ.symm_apply_apply _
      have sq : σ⁻¹ b = e.s q := by
        rw [bq,Equiv.Perm.mul_apply]
        exact σ.symm_apply_apply _
      have pq : p ≠ q := by
        rintro rfl
        exact h (ap.trans bq.symm)
      have cr (x y : Fin m) : total (Cable.crossing m e.i).left.toAdd x y =
          if (x = e.l ∧ y = e.r) ∨ (x = e.r ∧ y = e.l) then 1 else 0 := by
        rw [total,crossing_left e.bound,crossing_left e.bound]
        unfold pass
        have h₁ : (e.l : Fin m).val = e.i := rfl
        have h₂ : (e.r : Fin m).val = e.i+1 := rfl
        simp only [Fin.ext_iff,h₁,h₂]
        split_ifs <;> omega
      rw [sp,sq,cr]
      by_cases c₁ : p = e.l ∧ q = e.r
      · obtain ⟨rfl,rfl⟩ := c₁
        have ab : a < b := by rw [ap,bq]; exact hτ
        rw [e.s_l,e.s_r,ite_eq_left (iff_of_true e.lt ab),ite_eq_left (Or.inl ⟨rfl,rfl⟩),
          ite_eq_right (fun k => e.lt.asymm (k.mpr ab)),zero_add]
      by_cases c₂ : p = e.r ∧ q = e.l
      · obtain ⟨rfl,rfl⟩ := c₂
        have ab : b < a := by rw [ap,bq]; exact hτ
        rw [e.s_l,e.s_r,ite_eq_left (iff_of_false e.lt.asymm ab.asymm),
          ite_eq_left (Or.inr ⟨rfl,rfl⟩),ite_eq_right (fun k => ab.asymm (k.mp e.lt)),zero_add]
      · have keep : e.s p < e.s q ↔ p < q := by
          constructor
          · intro k
            rcases lt_trichotomy p q with l | l | l
            · exact l
            · exact absurd l pq
            · exact absurd (e.ordered l (fun s => c₂ ⟨s.2,s.1⟩)) k.asymm
          · exact fun k => e.ordered k c₁
        have no : ¬ ((p = e.l ∧ q = e.r) ∨ (p = e.r ∧ q = e.l)) := fun k => k.elim c₁ c₂
        rw [ite_eq_right no,add_zero]
        simp only [keep]
    · rw [no_desc _ hd,positive.one,map_one]
      change (0+0 : ℤ) = _
      rw [ite_eq_left (by rfl),add_zero]

/-- The winding numbers of the pairs of marks can be prescribed. -/
theorem exists_pure (k : Fin m → Fin m → ℤ) : ∃ c ∈ ordered m,
    ∀ i j, i < j → total (windings m c).left.toAdd i j = 2 * k i j := by
  classical
  have base (p q : Fin m) (hpq : p < q) : ∃ c ∈ ordered m, ∀ i j, i < j →
      total (windings m c).left.toAdd i j = if (i,j) = (p,q) then 2 else 0 := by
    have hv : p.val < q.val := hpq
    have hq := q.isLt
    refine ⟨twist m p.val (q.val-p.val+1) * (twist m (p.val+1) (q.val-p.val))⁻¹ *
      (twist m p.val (q.val-p.val))⁻¹ * twist m (p.val+1) (q.val-p.val-1),
      (ordered m).mul_mem ((ordered m).mul_mem ((ordered m).mul_mem (twist_pure _ _ _)
        ((ordered m).inv_mem (twist_pure _ _ _))) ((ordered m).inv_mem (twist_pure _ _ _)))
        (twist_pure _ _ _),fun i j hij => ?_⟩
    have pr {l t : ℕ} : (windings m (twist m l t)).right = 1 := ordered_right (twist_pure m l t)
    have pi {l t : ℕ} : (windings m (twist m l t))⁻¹.right = 1 := by
      rw [SemidirectProduct.inv_right,pr,inv_one]
    have tw {l t : ℕ} (h : l+t ≤ m) (a b : Fin m) :
        total (windings m (twist m l t)).left.toAdd a b = block l t a b + block l t b a := by
      rw [total,wind_twist h,wind_twist h]
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,total_mul,total_mul,total_mul,total_inv,total_inv]
    simp only [SemidirectProduct.mul_right,pr,pi,mul_one,inv_one,Equiv.Perm.one_apply]
    rw [tw (by omega),tw (by omega),tw (by omega),tw (by omega)]
    have hij' : i.val < j.val := hij
    unfold block
    by_cases e : (i,j) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [ite_eq_left rfl]
      split_ifs <;> omega
    · rw [ite_eq_right e]
      have n : ¬ (i.val = p.val ∧ j.val = q.val) := fun s =>
        e (Prod.ext (Fin.ext s.1) (Fin.ext s.2))
      split_ifs <;> omega
  have all (s : Finset (Fin m × Fin m)) : ∃ c ∈ ordered m, ∀ i j, i < j →
      total (windings m c).left.toAdd i j = if (i,j) ∈ s then 2 * k i j else 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,(ordered m).one_mem,fun i j _ => ?_⟩
      rw [map_one,ite_eq_right (Finset.notMem_empty _)]
      rfl
    | insert p s hp ih =>
      obtain ⟨c,hc,hs⟩ := ih
      by_cases h : p.1 < p.2
      · obtain ⟨d,hd,h₂⟩ := base p.1 p.2 h
        have pow (n : ℕ) : ∀ i j, i < j →
            total (windings m (d^n)).left.toAdd i j = n * if (i,j) = (p.1,p.2) then 2 else 0 := by
          induction n with
          | zero =>
            intro i j _
            rw [pow_zero,map_one,Nat.cast_zero,zero_mul]
            rfl
          | succ n ihn =>
            intro i j hij
            rw [pow_succ,map_mul,total_mul,ihn i j hij,ordered_right ((ordered m).pow_mem hd n),
              inv_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply,h₂ i j hij]
            push_cast
            ring
        have zpow (n : ℤ) : ∀ i j, i < j →
            total (windings m (d^n)).left.toAdd i j = n * if (i,j) = (p.1,p.2) then 2 else 0 := by
          intro i j hij
          cases n with
          | ofNat n =>
            rw [Int.ofNat_eq_natCast,zpow_natCast,pow n i j hij]
          | negSucc n =>
            rw [zpow_negSucc,map_inv,total_inv,ordered_right ((ordered m).pow_mem hd _),
              Equiv.Perm.one_apply,Equiv.Perm.one_apply,pow _ i j hij,Int.negSucc_eq]
            push_cast
            ring
        refine ⟨c * d ^ k p.1 p.2,(ordered m).mul_mem hc ((ordered m).zpow_mem hd _),
          fun i j hij => ?_⟩
        rw [map_mul,total_mul,hs i j hij,ordered_right hc,inv_one,Equiv.Perm.one_apply,
          Equiv.Perm.one_apply,zpow _ i j hij]
        by_cases e : (i,j) = p
        · subst e
          rw [ite_eq_right hp,ite_eq_left rfl,ite_eq_left (Finset.mem_insert_self _ _)]
          ring
        · rw [ite_eq_right (show ¬ (i,j) = (p.1,p.2) from e),mul_zero,add_zero]
          simp only [Finset.mem_insert,e,false_or]
      · refine ⟨c,hc,fun i j hij => ?_⟩
        have e : (i,j) ≠ p := by
          rintro rfl
          exact h hij
        rw [hs i j hij]
        simp only [Finset.mem_insert,e,false_or]
  obtain ⟨c,hc,h⟩ := all Finset.univ
  exact ⟨c,hc,fun i j hij => by rw [h i j hij,ite_eq_left (Finset.mem_univ _)]⟩

end Total

section Labels

theorem pow_polar (r : ℕ) (w : ℂ) : w ^ r =
    ((‖w‖ ^ r : ℝ) : ℂ) * Complex.exp (((r * w.arg : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [mul_pow,← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem arg_polar {ρ θ : ℝ} (hρ : 0 < ρ) (h₁ : -Real.pi < θ) (h₂ : θ ≤ Real.pi) :
    ((ρ : ℂ) * Complex.exp (θ * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hρ ⟨h₁,h₂⟩

theorem front_pow {w : ℂ} (hw : w ≠ 0) (h₁ : -(Real.pi/2) < r * w.arg)
    (h₂ : r * w.arg ≤ 3*Real.pi/2) : Front (w ^ r) ↔ r * w.arg ≤ Real.pi/2 := by
  rw [pow_polar]
  exact front_exp (pow_pos (norm_pos_iff.mpr hw) r) h₁ h₂

/-- The principal r-th roots. -/
def Narrow (r : ℕ) (w : ℂ) : Prop := -(Real.pi/2) < r * w.arg ∧ r * w.arg ≤ Real.pi/2

theorem Narrow.front {w : ℂ} (h : Narrow r w) (hw : w ≠ 0) : Front (w ^ r) :=
  (front_pow hw h.1 (by linarith [h.2,Real.pi_pos])).mpr h.2

theorem Narrow.arg {w : ℂ} (h : Narrow r w) (hw : w ≠ 0) : (w ^ r).arg = r * w.arg := by
  rw [pow_polar]
  exact arg_polar (pow_pos (norm_pos_iff.mpr hw) r) (by linarith [h.1,Real.pi_pos])
    (by linarith [h.2,Real.pi_pos])

theorem Narrow.unique [NeZero r] {w w' : ℂ} (h : Narrow r w) (h' : Narrow r w') (hw : w ≠ 0)
    (hw' : w' ≠ 0) (e : w ^ r = w' ^ r) : w = w' := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  refine Complex.ext_norm_arg ?_ ?_
  · have n := congrArg norm e
    rw [norm_pow,norm_pow] at n
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne r)).mp n
  · have a := h.arg hw
    rw [e,h'.arg hw'] at a
    exact (mul_left_cancel₀ hr a).symm

theorem arg_unturn [NeZero r] {w : ℂ} (hw : w ≠ 0) (h : 0 < r * w.arg) :
    (((turn r ^ (-1 : ℤ) : ℂˣ) : ℂ) * w).arg = w.arg - Real.pi / r := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (NeZero.pos r)
  have ha : 0 < w.arg := pos_of_mul_pos_right h hr.le
  have hp : Real.pi / r ≤ Real.pi := div_le_self Real.pi_pos.le hr'
  have hp' : 0 < Real.pi / r := div_pos Real.pi_pos hr
  have e : ((turn r ^ (-1 : ℤ) : ℂˣ) : ℂ) * w =
      (‖w‖ : ℂ) * Complex.exp (((w.arg - Real.pi / r : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [zpow_neg_one,Units.val_inv_eq_inv_val,turn,Units.val_mk0,← Complex.exp_neg,mul_left_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  exact arg_polar (norm_pos_iff.mpr hw) (by linarith) (by linarith [w.arg_le_pi])

theorem exists_narrow [NeZero r] {w : ℂ} (hw : w ≠ 0) (hf : Front (w ^ r)) :
    ∃ k : ℤ, Narrow r (((turn r ^ (2*k) : ℂˣ) : ℂ) * w) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (NeZero.pos r)
  have hc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  obtain ⟨-,h₁,h₂⟩ := front_arg hf
  let ρ : ℂ := (‖w‖ : ℂ) * Complex.exp ((((w ^ r).arg / r : ℝ) : ℂ) * Complex.I)
  have bound : |(w ^ r).arg / r| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    refine (abs_le.mpr ⟨h₁.le,h₂⟩).trans ?_
    nlinarith [Real.pi_pos]
  obtain ⟨b₁,b₂⟩ := abs_le.mp bound
  have arg : ρ.arg = (w ^ r).arg / r :=
    arg_polar (norm_pos_iff.mpr hw) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have nar : Narrow r ρ := by
    rw [Narrow,arg,mul_div_cancel₀ _ hr.ne']
    exact ⟨h₁,h₂⟩
  have pow : ρ ^ r = w ^ r := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (w ^ r)]
    rw [mul_pow,← Complex.exp_nat_mul,norm_pow]
    push_cast
    congr 2
    field_simp
  have one : (ρ / w) ^ r = 1 := by rw [div_pow,pow,div_self (pow_ne_zero r hw)]
  obtain ⟨i,-,hi⟩ := (Complex.isPrimitiveRoot_exp r (NeZero.ne r)).eq_pow_of_pow_eq_one one
  refine ⟨i,?_⟩
  have t : ((turn r ^ (2*(i:ℤ)) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) ^ i := by
    rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast,Units.val_pow_eq_pow_val,turn,Units.val_mk0,← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [t,hi,div_mul_cancel₀ _ hw]
  exact nar

variable [NeZero r]

/-- The roots of the intervals are the principal ones. -/
def Principal (u : Roots m r) : Prop := ∀ i j, i < j → Narrow r (u.w i j)

theorem Principal.rank_one {u : Roots m r} (h : Principal u) : rank u.conf = 1 := by
  apply rank_eq
  intro i j hij
  rw [Equiv.Perm.one_apply,Equiv.Perm.one_apply,u.conf_sub hij.le]
  exact (h i j hij).front (u.ne i j hij.ne)

/-- Principal roots remain principal after the braid of a small motion. -/
theorem Principal.near {v : Roots m r} (hv : Principal v) :
    ∀ᶠ v' in 𝓝 v, Principal ((positive (rank v'.conf))⁻¹ • v') := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (NeZero.pos r)
  have ev : ∀ᶠ v' : Roots m r in 𝓝 v, ∀ i j, i < j →
      -(Real.pi/2) < r * (v'.w i j).arg ∧ r * (v'.w i j).arg < Real.pi := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
    have slit : v.w i j ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun e => ?_,v.ne i j h.ne⟩
      have := (hv i j h).2
      rw [e] at this
      nlinarith [Real.pi_pos]
    have c : ContinuousAt (fun v' : Roots m r => (r : ℝ) * (v'.w i j).arg) v :=
      continuousAt_const.mul
        (ContinuousAt.comp (f := fun v' : Roots m r => v'.w i j) (Complex.continuousAt_arg slit)
          (Roots.w_continuous i j).continuousAt)
    exact (c.eventually (lt_mem_nhds (hv i j h).1)).and
      (c.eventually (gt_mem_nhds (by linarith [(hv i j h).2,Real.pi_pos])))
  filter_upwards [ev] with v' hv' i j hij
  let σ := rank v'.conf
  have right : (windings m (positive σ)⁻¹).right⁻¹ = σ := by
    rw [windings_right,map_inv,inv_inv,positions_positive]
  have right' : (windings m (positive σ)).right = σ := by
    rw [windings_right,positions_positive]
  have ne : σ i ≠ σ j := fun e => hij.ne (σ.injective e)
  have back (a : Fin m) : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
  have front : Front (v'.conf.val (σ j) - v'.conf.val (σ i)) := by
    rw [← rank_front]
    change σ⁻¹ (σ i) < σ⁻¹ (σ j)
    rw [back,back]
    exact hij
  change Narrow r (((positive σ)⁻¹ • v').w i j)
  rw [Roots.smul_w,right,map_inv,total_inv,right',total_positive σ _ _ ne,back,back]
  rcases lt_or_gt_of_ne ne with e | e
  · rw [ite_eq_left (iff_of_true hij e),neg_zero,zpow_zero,Units.val_one,one_mul]
    rw [v'.conf_sub e.le] at front
    obtain ⟨a,b⟩ := hv' _ _ e
    exact ⟨a,(front_pow (v'.ne _ _ e.ne) a (by linarith)).mp front⟩
  · rw [ite_eq_right (fun k => e.asymm (k.mp hij)),v'.symm]
    obtain ⟨a,b⟩ := hv' _ _ e
    have nz := v'.ne _ _ e.ne
    rw [← neg_sub,v'.conf_sub e.le,← front_not (pow_ne_zero r nz),
      front_pow nz a (by linarith),not_le] at front
    rw [Narrow,arg_unturn nz (by linarith [Real.pi_pos]),mul_sub,mul_div_cancel₀ _ hr.ne']
    exact ⟨by linarith,by linarith [Real.pi_pos]⟩

/-- A label is transported along open spheres. -/
theorem Principal.step {u : Roots m r} {b : Disk m} (h : Principal (b⁻¹ • u)) :
    ∀ᶠ u' in 𝓝 u, Principal ((b * (track m r).val u u')⁻¹ • u') := by
  filter_upwards [((continuous_const_smul b⁻¹).tendsto u).eventually h.near] with u' hu
  rw [← track_smul b⁻¹,track_val,cross,h.rank_one,inv_one,one_mul,mul_inv_rev,mul_smul]
  exact hu

/-- A braid which relates two principal spheres acts trivially. -/
theorem Principal.fixes {v : Roots m r} {d : Disk m} (h : Principal v) (h' : Principal (d • v))
    (v' : Roots m r) : d • v' = v' := by
  have p : positions m d = 1 := by
    have := v.rank_smul d
    rw [h.rank_one,h'.rank_one,mul_one] at this
    exact this.symm
  have q : (windings m d).right⁻¹ = 1 := by rw [windings_right,p,inv_one]
  have key : ∀ i j, i < j → ((turn r ^ total (windings m d).left.toAdd i j : ℂˣ) : ℂ) = 1 := by
    intro i j hij
    have nz := v.ne i j hij.ne
    have a := h' i j hij
    rw [Roots.smul_w,q,Equiv.Perm.one_apply,Equiv.Perm.one_apply] at a
    have even : Even (total (windings m d).left.toAdd i j) := by
      rw [honest_windings d i j hij,q]
      exact hij
    have e := a.unique (h i j hij) (mul_ne_zero (Units.ne_zero _) nz) nz (by
      rw [mul_pow,turn_zpow,ite_eq_left even,one_mul])
    exact (mul_eq_right₀ nz).mp e
  refine Roots.ext fun i j => ?_
  rw [Roots.smul_w,q,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
  rcases lt_trichotomy i j with e | e | e
  · rw [key i j e,one_mul]
  · rw [e,v'.diag,mul_zero]
  · rw [total_symm,key j i e,one_mul]

/-- Every open sphere has a label. -/
theorem exists_label (u : Roots m r) : ∃ b : Disk m, Principal (b⁻¹ • u) := by
  let b₀ := positive (rank u.conf)
  let v := b₀⁻¹ • u
  have hv : rank v.conf = 1 := by
    rw [u.rank_smul,map_inv,positions_positive,inv_mul_cancel]
  have front : ∀ i j, i < j → Front (v.w i j ^ r) := by
    intro i j hij
    rw [← v.conf_sub hij.le,← rank_front,hv]
    exact hij
  have ex : ∀ i j, ∃ k : ℤ, i < j → Narrow r (((turn r ^ (2*k) : ℂˣ) : ℂ) * v.w i j) := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨k,hk⟩ := exists_narrow (v.ne i j hij.ne) (front i j hij)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => absurd h hij⟩
  choose k hk using ex
  obtain ⟨c,hc,h⟩ := exists_pure k
  refine ⟨(c * b₀⁻¹)⁻¹,fun i j hij => ?_⟩
  rw [inv_inv,mul_smul,Roots.smul_w,h i j hij,ordered_right hc,inv_one]
  exact hk i j hij

variable (m r) in
/-- The braids which act trivially on the spheres. -/
def still : Subgroup (Disk m) := (MulAction.toPermHom (Disk m) (Roots m r)).ker

instance : (still m r).Normal := by unfold still; infer_instance

theorem mem_still {d : Disk m} : d ∈ still m r ↔ ∀ v : Roots m r, d • v = v := by
  rw [still,MonoidHom.mem_ker]
  exact Equiv.ext_iff

/-- Two labels of a sphere differ by a braid which acts trivially. -/
theorem Principal.ratio {u : Roots m r} {b c : Disk m} (hb : Principal (b⁻¹ • u))
    (hc : Principal (c⁻¹ • u)) : c⁻¹ * b ∈ still m r := by
  refine mem_still.mpr (hb.fixes ?_)
  rwa [mul_smul,smul_inv_smul]

theorem Principal.change {u : Roots m r} {b c : Disk m} (hb : Principal (b⁻¹ • u))
    (h : c⁻¹ * b ∈ still m r) : Principal (c⁻¹ • u) := by
  have e := mem_still.mp h (b⁻¹ • u)
  rw [mul_smul,smul_inv_smul] at e
  rwa [e]

end Labels

end LeanK6.PeriodMaps.Spheres
end
