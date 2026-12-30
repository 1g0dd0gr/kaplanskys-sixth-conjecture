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

public import LeanK6.Rigidity.SphereActions.Univ
public import LeanK6.Rigidity.SphereActions.Acting
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. The labelled configurations parametrize a dense part of the space
of labelled stable spheres. Two labelled configurations near the same
labelled stable sphere are joined there, up to the r-th powers of the
twists. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

variable {m r : ℕ} [NeZero r]

section Unique

/-- Two spheres have the same marks up to a translation. -/
def Same (x y : Conf m) : Prop := ∀ i j, x.val j - x.val i = y.val j - y.val i

theorem Same.symm {x y : Conf m} (h : Same x y) : Same y x := fun i j => (h i j).symm

theorem Same.trans {x y z : Conf m} (h : Same x y) (k : Same y z) : Same x z := fun i j =>
  (h i j).trans (k i j)

theorem Same.rank {x y : Conf m} (h : Same x y) : rank x = rank y :=
  rank_ext fun i j => by rw [h i j]

theorem Same.cross {x y x' y' : Conf m} (h : Same x x') (k : Same y y') :
    cross x y = cross x' y' := by rw [Spheres.cross,Spheres.cross,h.rank,k.rank]

/-- The open sphere is determined by its marks and a label. -/
theorem Principal.unique {b : Disk m} {u v : Roots m r} (hu : Principal (b⁻¹ • u))
    (hv : Principal (b⁻¹ • v)) (h : Same u.conf v.conf) : u = v := by
  have h' : Same (b⁻¹ • u).conf (b⁻¹ • v).conf := fun i j => by
    rw [Roots.conf_smul,Roots.conf_smul]
    exact h _ _
  have key : ∀ i j, i < j → (b⁻¹ • u).w i j = (b⁻¹ • v).w i j := by
    intro i j hij
    refine (hu i j hij).unique (hv i j hij) (Roots.ne _ i j hij.ne) (Roots.ne _ i j hij.ne) ?_
    rw [← Roots.conf_sub _ hij.le,← Roots.conf_sub _ hij.le]
    exact h' i j
  have e : b⁻¹ • u = b⁻¹ • v := by
    refine Roots.ext fun i j => ?_
    rcases lt_trichotomy i j with h | h | h
    · exact key i j h
    · rw [h,Roots.diag,Roots.diag]
    · rw [Roots.symm,key j i h,Roots.symm]
  exact smul_left_cancel _ e

/-- Every configuration has roots. -/
theorem exists_roots (x : Conf m) : ∃ u : Roots m r, Same u.conf x := by
  have ex (z : ℂ) : ∃ w : ℂ, w ^ r = z := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos r)
  choose ρ hρ using ex
  let w (i j : Fin m) : ℂ := ρ (x.val (max i j) - x.val (min i j))
  have pow (i j : Fin m) (h : i ≤ j) : w i j ^ r = x.val j - x.val i := by
    change ρ _ ^ r = _
    rw [hρ,max_eq_right h,min_eq_left h]
  let u : Roots m r := {
    w := w
    symm := fun i j => by change ρ _ = ρ _; rw [max_comm,min_comm]
    diag := fun i => by
      have := pow i i le_rfl
      rw [sub_self] at this
      exact pow_eq_zero_iff (NeZero.ne r) |>.mp this
    ne := fun i j h e => by
      rcases lt_or_gt_of_ne h with k | k
      · have := pow i j k.le
        rw [e,zero_pow (NeZero.ne r)] at this
        exact h (x.property (sub_eq_zero.mp this.symm)).symm
      · have := pow j i k.le
        have s : w j i = w i j := by change ρ _ = ρ _; rw [max_comm,min_comm]
        rw [s,e,zero_pow (NeZero.ne r)] at this
        exact h (x.property (sub_eq_zero.mp this.symm))
    add := fun i k j h₁ h₂ => by
      rw [pow i k h₁,pow k j h₂,pow i j (h₁.trans h₂)]
      ring }
  have key (i j : Fin m) (h : i ≤ j) : u.conf.val j - u.conf.val i = x.val j - x.val i := by
    rw [u.conf_sub h]
    exact pow i j h
  refine ⟨u,fun i j => ?_⟩
  rcases le_total i j with h | h
  · exact key i j h
  · rw [← neg_sub,key j i h,neg_sub]

/-- Every labelled configuration has roots for which the label is principal. -/
theorem exists_principal (x : Conf m) {b : Disk m} (h : positions m b = rank x) :
    ∃ u : Roots m r, Principal (b⁻¹ • u) ∧ Same u.conf x := by
  obtain ⟨v,hv⟩ := exists_roots (r := r) x
  obtain ⟨c,hc⟩ := exists_label v
  have pc : positions m c = rank x := by
    have := hc.rank_one
    rw [Roots.rank_smul,map_inv,inv_mul_eq_one] at this
    rw [this,hv.rank]
  refine ⟨(b * c⁻¹) • v,?_,?_⟩
  · rw [mul_smul,inv_smul_smul]
    exact hc
  · intro i j
    rw [Roots.conf_smul,map_mul,map_inv,h,pc,mul_inv_cancel,inv_one]
    exact hv i j

end Unique

section Section

/-- Roots for a configuration close to the one of v. -/
def nearRoots (v : Roots m r) (x : Conf m) : Roots m r where
  w i j := v.w i j * Complex.exp (Complex.log ((x.val j - x.val i) /
    (v.conf.val j - v.conf.val i)) / r)
  symm i j := by
    rw [v.symm i j,← neg_sub (x.val i),← neg_sub (v.conf.val i),neg_div_neg_eq]
  diag i := by rw [v.diag,zero_mul]
  ne i j h := mul_ne_zero (v.ne i j h) (Complex.exp_ne_zero _)
  add i k j h₁ h₂ := by
    have key (i j : Fin m) (h : i ≤ j) : (v.w i j * Complex.exp (Complex.log
        ((x.val j - x.val i) / (v.conf.val j - v.conf.val i)) / r)) ^ r = x.val j - x.val i := by
      rcases h.eq_or_lt with rfl | h
      · rw [v.diag,zero_mul,zero_pow (NeZero.ne r),sub_self]
      have n₁ : x.val j - x.val i ≠ 0 := sub_ne_zero.mpr fun e => h.ne (x.property e).symm
      have n₂ : v.conf.val j - v.conf.val i ≠ 0 :=
        sub_ne_zero.mpr fun e => h.ne (v.conf.property e).symm
      rw [mul_pow,← v.conf_sub h.le,← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne r)),Complex.exp_log (div_ne_zero n₁ n₂),
        mul_div_cancel₀ _ n₂]
    rw [key i k h₁,key k j h₂,key i j (h₁.trans h₂)]
    ring

theorem nearRoots_conf (v : Roots m r) (x : Conf m) : Same (nearRoots v x).conf x := by
  have key (i j : Fin m) (h : i ≤ j) :
      (nearRoots v x).conf.val j - (nearRoots v x).conf.val i = x.val j - x.val i := by
    rw [(nearRoots v x).conf_sub h]
    rcases h.eq_or_lt with rfl | h
    · rw [Roots.diag,zero_pow (NeZero.ne r),sub_self]
    have n₁ : x.val j - x.val i ≠ 0 := sub_ne_zero.mpr fun e => h.ne (x.property e).symm
    have n₂ : v.conf.val j - v.conf.val i ≠ 0 :=
      sub_ne_zero.mpr fun e => h.ne (v.conf.property e).symm
    change (v.w i j * Complex.exp (Complex.log
        ((x.val j - x.val i) / (v.conf.val j - v.conf.val i)) / r)) ^ r = _
    rw [mul_pow,← v.conf_sub h.le,← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne r)),Complex.exp_log (div_ne_zero n₁ n₂),
      mul_div_cancel₀ _ n₂]
  intro i j
  rcases le_total i j with h | h
  · exact key i j h
  · rw [← neg_sub,key j i h,neg_sub]

theorem nearRoots_self {v : Roots m r} {x : Conf m} (h : Same v.conf x) : nearRoots v x = v := by
  refine Roots.ext fun i j => ?_
  change v.w i j * _ = _
  by_cases e : i = j
  · rw [e,v.diag,zero_mul]
  have n₂ : v.conf.val j - v.conf.val i ≠ 0 :=
    sub_ne_zero.mpr fun k => e (v.conf.property k).symm
  rw [← h i j,div_self n₂,Complex.log_one,zero_div,Complex.exp_zero,mul_one]

theorem nearRoots_continuousAt {v : Roots m r} {x : Conf m} (h : Same v.conf x) :
    ContinuousAt (nearRoots v) x := by
  refine Roots.continuousAt_of fun i j => ?_
  change ContinuousAt (fun x : Conf m => v.w i j * Complex.exp (Complex.log
        ((x.val j - x.val i) / (v.conf.val j - v.conf.val i)) / r)) x
  by_cases e : i = j
  · subst e
    simp only [v.diag,zero_mul]
    exact continuousAt_const
  have n₂ : v.conf.val j - v.conf.val i ≠ 0 :=
    sub_ne_zero.mpr fun k => e (v.conf.property k).symm
  have c (i : Fin m) : Continuous fun x : Conf m => x.val i :=
    (continuous_apply i).comp continuous_subtypeVal
  refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
    (ContinuousAt.div_const (ContinuousAt.clog (((c j).sub (c i)).div_const _).continuousAt ?_) _))
  change (x.val j - x.val i) / (v.conf.val j - v.conf.val i) ∈ _
  rw [← h i j,div_self n₂]
  exact Complex.one_mem_slitPlane

end Section

section RootMap

/-- The open sphere of a labelled configuration. -/
def Univ.roots (r : ℕ) [NeZero r] (e : Univ m) : Roots m r :=
  (exists_principal e.proj e.label_positions).choose

theorem Univ.roots_principal (e : Univ m) : Principal (e.label⁻¹ • e.roots r) :=
  (exists_principal e.proj e.label_positions).choose_spec.1

theorem Univ.roots_same (e : Univ m) : Same (e.roots r).conf e.proj :=
  (exists_principal e.proj e.label_positions).choose_spec.2

theorem Univ.roots_eq (e : Univ m) {u : Roots m r} (h : Principal (e.label⁻¹ • u))
    (k : Same u.conf e.proj) : e.roots r = u :=
  e.roots_principal.unique h (e.roots_same.trans k.symm)

theorem Univ.roots_continuous : Continuous (Univ.roots (m := m) r) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  let v := e.roots r
  have hv : Same v.conf e.proj := e.roots_same
  have c : ContinuousAt (fun e' : Univ m => nearRoots v e'.proj) e :=
    ContinuousAt.comp (f := fun e' : Univ m => e'.proj) (nearRoots_continuousAt hv)
      Univ.continuous_proj.continuousAt
  have near : ∀ᶠ e' : Univ m in 𝓝 e,
      Principal ((e.label * (track m r).val v (nearRoots v e'.proj))⁻¹ • nearRoots v e'.proj) := by
    have t : Tendsto (fun e' : Univ m => nearRoots v e'.proj) (𝓝 e) (𝓝 v) := by
      have := c.tendsto
      rwa [show nearRoots v e.proj = v from nearRoots_self hv] at this
    exact t.eventually e.roots_principal.step
  refine c.congr ?_
  filter_upwards [near,Univ.label_near e] with e' h₁ h₂
  refine (e'.roots_eq ?_ (nearRoots_conf _ _)).symm
  rw [h₂,← hv.cross (nearRoots_conf v e'.proj)]
  exact h₁

end RootMap

section Action

theorem cross_permute (σ : Perm m) (x y : Conf m) :
    cross (permute σ x) (permute σ y) = cross x y := by
  rw [cross,cross,rank_permute,rank_permute]
  congr 1
  group

namespace Univ

/-- A braid moves the marks and multiplies the label. -/
instance action : MulAction (Disk m) (Univ m) where
  smul g e := mk (permute (positions m g)⁻¹ e.proj) (g * e.label) (by
    rw [map_mul,label_positions,rank_permute,inv_inv])
  one_smul e := by
    refine ext ?_ ((label_mk _).trans (one_mul _))
    change permute (positions m 1)⁻¹ e.proj = e.proj
    rw [map_one,inv_one]
    rfl
  mul_smul g h e := by
    refine ext ?_ ?_
    · change permute (positions m (g*h))⁻¹ e.proj =
        permute (positions m g)⁻¹ (permute (positions m h)⁻¹ e.proj)
      rw [map_mul,mul_inv_rev]
      rfl
    · refine (label_mk _).trans (Eq.trans ?_ (label_mk _).symm)
      rw [mul_assoc]
      exact congrArg _ (label_mk _).symm

theorem smul_proj (g : Disk m) (e : Univ m) :
    (g • e).proj = permute (positions m g)⁻¹ e.proj := rfl

theorem smul_label (g : Disk m) (e : Univ m) : (g • e).label = g * e.label := label_mk _

instance : ContinuousConstSMul (Disk m) (Univ m) where
  continuous_const_smul g := by
    refine continuous_iff_continuousAt.mpr fun e => continuousAt_of ?_ ?_
    · exact (permute (positions m g)⁻¹).continuous.continuousAt.comp continuous_proj.continuousAt
    · filter_upwards [label_near e] with e' h
      rw [smul_label,smul_label,smul_proj,smul_proj,cross_permute,h,mul_assoc]

theorem roots_smul (g : Disk m) (e : Univ m) : (g • e).roots r = g • e.roots r := by
  refine (g • e).roots_eq ?_ ?_
  · rw [smul_label,mul_inv_rev,mul_smul,inv_smul_smul]
    exact e.roots_principal
  · intro i j
    rw [Roots.conf_smul]
    exact e.roots_same _ _

end Univ
end Action

namespace Labelled

theorem ext_at {p q : Labelled m r} {u : Roots m r} (h₁ : p.proj = u.toStable)
    (h₂ : q.proj = u.toStable) (h : p.patch.f u = q.patch.f u) : p = q :=
  ext (h₁.trans h₂.symm) (by
    intro h'
    rw [h₁] at h'
    exact stalk_self h' h)

theorem exists_over (u : Roots m r) {x : Bar m r} (h : Marked x u) :
    ∃ p : Labelled m r, p.proj = u.toStable ∧ p.patch.f u = x := by
  obtain ⟨q,hq,-⟩ := exists_patch u.toStable univ_mem
  let c : quiet m r := ⟨x * (q.f u)⁻¹,h.ratio (q.marked u hq)⟩
  refine ⟨point u.toStable (q.shift c),rfl,?_⟩
  have e := stalk_self (patch_point (q := q.shift c) hq)
  exact e.trans (inv_mul_cancel_right _ _)

/-- The labelled stable sphere of a labelled configuration. -/
def param (r : ℕ) [NeZero r] (e : Univ m) : Labelled m r :=
  (exists_over (e.roots r) (x := QuotientGroup.mk' (relators m r) e.label)
    ⟨e.label,rfl,e.roots_principal⟩).choose

theorem param_proj (e : Univ m) : (param r e).proj = (e.roots r).toStable :=
  (exists_over (e.roots r) (x := QuotientGroup.mk' (relators m r) e.label)
    ⟨e.label,rfl,e.roots_principal⟩).choose_spec.1

theorem param_label (e : Univ m) :
    (param r e).patch.f (e.roots r) = QuotientGroup.mk' (relators m r) e.label :=
  (exists_over (e.roots r) (x := QuotientGroup.mk' (relators m r) e.label)
    ⟨e.label,rfl,e.roots_principal⟩).choose_spec.2

theorem param_eq {e : Univ m} {p : Labelled m r} (h : p.proj = (e.roots r).toStable)
    (k : p.patch.f (e.roots r) = QuotientGroup.mk' (relators m r) e.label) : param r e = p :=
  ext_at (param_proj e) h ((param_label e).trans k.symm)

theorem param_continuous : Continuous (param (m := m) r) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  have cp : Continuous fun e : Univ m => (param r e).proj := by
    have h : (fun e : Univ m => (param r e).proj) = fun e => (e.roots r).toStable :=
      funext param_proj
    rw [h]
    exact Roots.toStable_continuous.comp Univ.roots_continuous
  let q := (param r e).patch
  have hq : (param r e).proj ∈ q.V := (param r e).mem_patch
  refine continuousAt_of cp.continuousAt q hq ?_
  have flat := (Univ.roots_continuous (r := r)).continuousAt.eventually
    (q.flat (e.roots r) (by
      change (e.roots r).toStable ∈ q.V
      rw [← param_proj]
      exact hq))
  filter_upwards [cp.continuousAt.eventually (q.opens.mem_nhds hq),flat,Univ.label_near e]
    with e' h₁ h₂ h₃
  refine Patch.agree (param r e').mem_patch h₁ ?_
  intro h'
  rw [param_proj] at h'
  refine stalk_self h' ?_
  change (param r e').patch.f (e'.roots r) = q.f (e'.roots r)
  rw [param_label,h₂,show q.f (e.roots r) = _ from param_label e,h₃,map_mul,
    ← (e.roots_same (r := r)).cross (e'.roots_same (r := r))]
  rfl

theorem param_smul (g : Disk m) (e : Univ m) : param r (g • e) = g • param r e := by
  refine param_eq ?_ ?_
  · rw [smul_proj,param_proj,Univ.roots_smul,Roots.smul_stable]
  · have h := smul_patch g (param r e)
    rw [param_proj,← Roots.smul_stable,← Univ.roots_smul] at h
    rw [stalk_self h,Univ.roots_smul,inv_smul_smul,param_label,Univ.smul_label,map_mul]

theorem param_same {e e' : Univ m} (h : e.label = e'.label) (k : Same e.proj e'.proj) :
    param r e = param r e' := by
  have hr : e.roots r = e'.roots r := e.roots_eq (by rw [h]; exact e'.roots_principal)
    (e'.roots_same.trans k.symm)
  refine param_eq ?_ ?_
  · rw [param_proj,hr]
  · rw [hr,param_label,h]

/-- The section of the labels near a labelled sphere. -/
theorem point_continuousAt (p : Labelled m r) : ContinuousAt (fun y => point y p.patch) p.proj := by
  refine continuousAt_of continuousAt_id p.patch p.mem_patch ?_
  filter_upwards [p.patch.opens.mem_nhds p.mem_patch] with y hy
  exact patch_point hy

theorem param_dense : DenseRange (param (m := m) r) := by
  intro p
  rw [mem_closure_iff_nhds]
  intro O hO
  have near : ∀ᶠ y in 𝓝 p.proj, point y p.patch ∈ O ∧ y ∈ p.patch.V := by
    refine ((point_continuousAt p).eventually ?_).and (p.patch.opens.mem_nhds p.mem_patch)
    change ∀ᶠ y in 𝓝 (point p.proj p.patch), y ∈ O
    rw [point_patch]
    exact hO
  obtain ⟨V,hV,o,hy⟩ := mem_nhds_iff.mp near
  obtain ⟨u,hu⟩ := dense_open.exists_mem_open o ⟨_,hy⟩
  obtain ⟨h₁,h₂⟩ := hV hu
  obtain ⟨b,hb,hp⟩ := p.patch.marked u h₂
  let e : Univ m := Univ.mk u.conf b (by
    have := hp.rank_one
    rw [Roots.rank_smul,map_inv,inv_mul_eq_one] at this
    exact this)
  have hl : e.label = b := Univ.label_mk _
  have hr : e.roots r = u := e.roots_eq (by rw [hl]; exact hp) fun _ _ => rfl
  refine ⟨_,h₁,e,?_⟩
  refine param_eq ?_ ?_
  · rw [hr]
    rfl
  · rw [hr,hl,hb]
    exact stalk_self (patch_point h₂)

end Labelled

section Join

theorem positive_one : positive (1 : Perm m) = 1 := positive.one m

/-- Labelled configurations with the same label which differ by a
translation are joined over one labelled stable sphere. -/
theorem joined_same {e e' : Univ m} (h : e.label = e'.label) (k : Same e.proj e'.proj) :
    JoinedIn (Labelled.param r ⁻¹' {Labelled.param r e}) e e' := by
  have shift (i j : Fin m) : e'.proj.val j - e.proj.val j = e'.proj.val i - e.proj.val i := by
    linear_combination -(k i j)
  let x (t : unitInterval) : Conf m := ⟨fun i => e.proj.val i +
    ((t : ℝ) : ℂ) * (e'.proj.val i - e.proj.val i),fun i j hij => by
      dsimp only at hij
      rw [shift i j] at hij
      exact e.proj.property (add_right_cancel hij)⟩
  have hx (t : unitInterval) : Same e.proj (x t) := fun i j => by
    change _ = (e.proj.val j + _ * (e'.proj.val j - e.proj.val j)) -
      (e.proj.val i + _ * (e'.proj.val i - e.proj.val i))
    rw [shift i j]
    ring
  let Γ (t : unitInterval) : Univ m := Univ.mk (x t) e.label (by
    rw [Univ.label_positions]
    exact (hx t).rank)
  have lab (t : unitInterval) : (Γ t).label = e.label := Univ.label_mk _
  have cx : Continuous x := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fun_prop
  have c : Continuous Γ := by
    refine continuous_iff_continuousAt.mpr fun t => Univ.continuousAt_of cx.continuousAt ?_
    refine Eventually.of_forall fun s => ?_
    rw [lab,lab]
    change _ = e.label * cross (x t) (x s)
    rw [cross,← (hx t).rank,← (hx s).rank,inv_mul_cancel,positive_one,mul_one]
  refine ⟨⟨⟨Γ,c⟩,?_,?_⟩,fun t => ?_⟩
  · refine Univ.ext (Subtype.ext (funext fun i => ?_)) (lab 0)
    change e.proj.val i + (((0 : unitInterval) : ℝ) : ℂ) * _ = _
    rw [Set.Icc.coe_zero,Complex.ofReal_zero,zero_mul,add_zero]
  · refine Univ.ext (Subtype.ext (funext fun i => ?_)) ((lab 1).trans h)
    change e.proj.val i + (((1 : unitInterval) : ℝ) : ℂ) * _ = _
    rw [Set.Icc.coe_one,Complex.ofReal_one,one_mul,add_sub_cancel]
  · exact (Labelled.param_same (lab t).symm (hx t)).symm

/-- A path of open spheres inside a patch lifts to labelled configurations. -/
theorem lift_inside (q : Patch m r) {u u' : Roots m r} (γ : Path u u')
    (hγ : ∀ t, (γ t).toStable ∈ q.V) {b : Disk m} (hb : QuotientGroup.mk' (relators m r) b = q.f u)
    (hp : Principal (b⁻¹ • u)) :
    ∃ Γ : C(unitInterval,Univ m), (∀ t, (Γ t).proj = (γ t).conf) ∧ (Γ 0).label = b ∧
      QuotientGroup.mk' (relators m r) (Γ 1).label = q.f u' ∧
      ∀ t, Labelled.param r (Γ t) = Labelled.point (γ t).toStable q := by
  let p : C(unitInterval,Conf m) := ⟨fun t => (γ t).conf,Roots.conf_continuous.comp γ.continuous⟩
  obtain ⟨Γ,h₁,h₂,h₃⟩ := Univ.along p (b := b) (by
    have := hp.rank_one
    rw [Roots.rank_smul,map_inv,inv_mul_eq_one] at this
    rw [this]
    exact congrArg (fun v : Roots m r => rank v.conf) γ.source.symm)
  have f₁ : (bars m r).Flat γ fun t => QuotientGroup.mk' (relators m r) (Γ t).label := fun t => by
    filter_upwards [h₃ t] with s hs
    rw [hs,map_mul]
    rfl
  have f₂ : (bars m r).Flat γ fun t => q.f (γ t) := fun t =>
    (γ.continuous.tendsto t).eventually (q.flat (γ t) (hγ t))
  have eq := f₁.unique f₂ (s := 0) (by rw [h₂,hb,γ.source])
  have lab (t : unitInterval) : QuotientGroup.mk' (relators m r) (Γ t).label = q.f (γ t) :=
    congrFun eq t
  have rt (t : unitInterval) : (Γ t).roots r = γ t := by
    refine (Γ t).roots_eq ?_ fun i j => by rw [h₁]; rfl
    obtain ⟨c,hc,pc⟩ := q.marked _ (hγ t)
    refine pc.change (relators_still ?_)
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (relators m r) ((Γ t).label⁻¹ * c) = 1
    rw [map_mul,map_inv,hc,lab t,inv_mul_cancel]
  refine ⟨Γ,h₁,h₂,by rw [lab 1,γ.target],fun t => ?_⟩
  refine Labelled.param_eq ?_ ?_
  · rw [rt]
    rfl
  · rw [rt,lab]
    exact stalk_self (Labelled.patch_point (hγ t))

/-- Near a labelled stable sphere the labelled configurations are joined up
to the relators. -/
theorem param_join (p : Labelled m r) {O : Set (Labelled m r)} (hO : O ∈ 𝓝 p) :
    ∃ O' ∈ 𝓝 p, ∀ e e' : Univ m, Labelled.param r e ∈ O' → Labelled.param r e' ∈ O' →
      ∃ n ∈ relators m r, JoinedIn (Labelled.param r ⁻¹' O) e (n • e') := by
  have near : ∀ᶠ y in 𝓝 p.proj, Labelled.point y p.patch ∈ O ∧ y ∈ p.patch.V := by
    refine ((Labelled.point_continuousAt p).eventually ?_).and
      (p.patch.opens.mem_nhds p.mem_patch)
    change ∀ᶠ y in 𝓝 (Labelled.point p.proj p.patch), y ∈ O
    rw [Labelled.point_patch]
    exact hO
  obtain ⟨s,hy,hs,hc⟩ := exists_patch p.proj near
  refine ⟨{p' | p'.proj ∈ s.V ∧ p' = Labelled.point p'.proj p.patch},?_,?_⟩
  · filter_upwards [Labelled.continuous_proj.continuousAt.eventually (s.opens.mem_nhds hy),
      p.patch_near] with p' h₁ h₂
    refine ⟨h₁,Labelled.ext rfl (Eventually.frequently ?_)⟩
    filter_upwards [h₂,Labelled.patch_point (hs h₁).2] with u a b
    exact a.trans b.symm
  rintro e e' ⟨h₁,h₂⟩ ⟨k₁,k₂⟩
  have val {e : Univ m} (h₁ : (Labelled.param r e).proj ∈ s.V)
      (h₂ : Labelled.param r e = Labelled.point (Labelled.param r e).proj p.patch) :
      (e.roots r).toStable ∈ s.V ∧
        QuotientGroup.mk' (relators m r) e.label = p.patch.f (e.roots r) := by
    rw [Labelled.param_proj] at h₁
    refine ⟨h₁,?_⟩
    rw [← Labelled.param_label,h₂,Labelled.param_proj]
    exact stalk_self (Labelled.patch_point (hs h₁).2)
  obtain ⟨a₁,a₂⟩ := val h₁ h₂
  obtain ⟨b₁,b₂⟩ := val k₁ k₂
  obtain ⟨γ,hγ⟩ := hc.joinedIn _ a₁ _ b₁
  obtain ⟨Γ,l₁,l₂,l₃,l₄⟩ := lift_inside p.patch γ (fun t => (hs (hγ t)).2) a₂ e.roots_principal
  have inO (t : unitInterval) : Labelled.param r (Γ t) ∈ O := by
    rw [l₄]
    exact (hs (hγ t)).1
  have j₁ : JoinedIn (Labelled.param r ⁻¹' O) e (Γ 0) := by
    refine (joined_same (r := r) l₂.symm ?_).mono ?_
    · rw [l₁,γ.source]
      exact e.roots_same.symm
    · rintro z hz
      rw [Set.mem_preimage,Set.mem_singleton_iff] at hz
      have q := inO 0
      rw [← Labelled.param_same (r := r) l₂.symm (by
        rw [l₁,γ.source]
        exact e.roots_same.symm)] at q
      rw [Set.mem_preimage,hz]
      exact q
  have j₂ : JoinedIn (Labelled.param r ⁻¹' O) (Γ 0) (Γ 1) := ⟨⟨Γ,rfl,rfl⟩,inO⟩
  let n := (Γ 1).label * e'.label⁻¹
  have hn : n ∈ relators m r := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (relators m r) n = 1
    rw [map_mul,map_inv,l₃,b₂,mul_inv_cancel]
  have pn : positions m n = 1 := by
    rw [map_mul,map_inv,Univ.label_positions,Univ.label_positions,l₁,γ.target,
      ← (e'.roots_same (r := r)).rank,mul_inv_cancel]
  have sm : Same (Γ 1).proj (n • e').proj := by
    rw [l₁,γ.target,Univ.smul_proj,pn,inv_one]
    exact e'.roots_same
  have lm : (Γ 1).label = (n • e').label := by
    rw [Univ.smul_label,inv_mul_cancel_right]
  have j₃ : JoinedIn (Labelled.param r ⁻¹' O) (Γ 1) (n • e') := by
    refine (joined_same (r := r) lm sm).mono ?_
    rintro z hz
    rw [Set.mem_preimage,Set.mem_singleton_iff] at hz
    rw [Set.mem_preimage,hz]
    exact inO 1
  exact ⟨n,hn,(j₁.trans j₂).trans j₃⟩

end Join

end LeanK6.PeriodMaps.Spheres
end
