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

public import LeanK6.Rigidity.SphereActions.Chamber
public import LeanK6.ColoredSpheres.Cabling.Clutch

@[expose] public section

set_option autoImplicit false

/-! §4.2. Clutching of stable spheres. A sphere with s marks is glued into
the mark a of a sphere with t marks. The ratios of the glued sphere are the
ones of its two parts, and it is the limit of open spheres in which the s
marks form a small cluster about the mark a. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

/-- The marks l, ..., l+t-1. -/
def run (m l t : ℕ) : Set (Fin m) := {i | l ≤ i.val ∧ i.val < l+t}

theorem mem_run {m l t : ℕ} {i : Fin m} : i ∈ run m l t ↔ l ≤ i.val ∧ i.val < l+t := Iff.rfl

/-- The numbers of marks of a glued sphere. -/
structure Join (t s n a : ℕ) : Prop where
  sum : t+s = n+1
  mark : a < t
  one : 1 ≤ s

namespace Join
variable {t s n a r : ℕ} (J : Join t s n a)

/-- The mark of the outer sphere below a mark. -/
def out (i : Fin n) : Fin t :=
  ⟨if i.val < a then i.val else if i.val < a+s then a else i.val-(s-1),by
    have := i.isLt
    have := J.sum
    have := J.mark
    have := J.one
    split_ifs <;> omega⟩

/-- The mark of the inner sphere. -/
def into (i : Fin n) : Fin s :=
  ⟨if a ≤ i.val ∧ i.val < a+s then i.val-a else 0,by
    have := J.one
    split_ifs <;> omega⟩

theorem out_val (i : Fin n) : (J.out i).val =
    if i.val < a then i.val else if i.val < a+s then a else i.val-(s-1) := rfl

theorem into_val (i : Fin n) : (J.into i).val =
    if a ≤ i.val ∧ i.val < a+s then i.val-a else 0 := rfl

theorem out_run {i : Fin n} (h : i ∈ run n a s) : (J.out i).val = a := by
  rw [mem_run] at h
  rw [out_val,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem into_run {i : Fin n} (h : i ∈ run n a s) : (J.into i).val = i.val-a := by
  rw [mem_run] at h
  rw [into_val,ite_eq_left h]

theorem out_same {i j : Fin n} (hi : i ∈ run n a s) (hj : j ∈ run n a s) : J.out i = J.out j :=
  Fin.ext ((J.out_run hi).trans (J.out_run hj).symm)

theorem out_lt {i j : Fin n} (h : i < j) (hij : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    J.out i < J.out j := by
  have h' : i.val < j.val := h
  have := J.one
  rw [mem_run,mem_run] at hij
  rw [Fin.lt_def,out_val,out_val]
  split_ifs <;> omega

theorem out_ne {i j : Fin n} (h : i ≠ j) (hij : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    J.out i ≠ J.out j := by
  rcases lt_or_gt_of_ne h with k | k
  · exact (J.out_lt k hij).ne
  · exact (J.out_lt k fun q => hij ⟨q.2,q.1⟩).ne'

theorem into_lt {i j : Fin n} (h : i < j) (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    J.into i < J.into j := by
  have h' : i.val < j.val := h
  rw [Fin.lt_def,J.into_run hi,J.into_run hj]
  rw [mem_run] at hi hj
  omega

theorem into_ne {i j : Fin n} (h : i ≠ j) (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    J.into i ≠ J.into j := by
  rcases lt_or_gt_of_ne h with k | k
  · exact (J.into_lt k hi hj).ne
  · exact (J.into_lt k hj hi).ne'

/-- The ratios of a glued sphere. -/
def ratio (y₁ : Ratios t) (y₂ : Ratios s) : Ratios n := fun i j k =>
  if i ∈ run n a s ∧ k ∈ run n a s then
    if j ∈ run n a s then y₂ (J.into i) (J.into j) (J.into k) else
      if i = k then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty
  else y₁ (J.out i) (J.out j) (J.out k)

theorem ratio_continuous : Continuous fun p : Ratios t × Ratios s => J.ratio p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
  unfold ratio
  split_ifs
  · fun_prop
  · exact continuous_const
  · exact continuous_const
  · fun_prop

section Approach
variable [NeZero r] (u₁ : Roots t r) (u₂ : Roots s r)

/-- The marks of a sphere with a cluster of the size ε. -/
def point (ε : ℝ) (i : Fin n) : ℂ :=
  u₁.conf.val (J.out i) + if i ∈ run n a s then (ε : ℂ) ^ r * u₂.conf.val (J.into i) else 0

/-- The change of the difference of two marks. -/
def shift (ε : ℝ) (i j : Fin n) : ℂ := (J.point u₁ u₂ ε j - J.point u₁ u₂ ε i) /
  (u₁.conf.val (J.out j) - u₁.conf.val (J.out i))

/-- The roots of the differences. -/
def root (ε : ℝ) (i j : Fin n) : ℂ :=
  if i ∈ run n a s ∧ j ∈ run n a s then (ε : ℂ) * u₂.w (J.into i) (J.into j) else
    u₁.w (J.out i) (J.out j) * Complex.exp (Complex.log (J.shift u₁ u₂ ε i j) / r)

theorem point_tendsto (i : Fin n) :
    Tendsto (fun ε : ℝ => J.point u₁ u₂ ε i) (𝓝[>] 0) (𝓝 (u₁.conf.val (J.out i))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have c : Continuous fun ε : ℝ => J.point u₁ u₂ ε i := by
    unfold point
    split_ifs <;> fun_prop
  have := c.tendsto 0
  have e : J.point u₁ u₂ 0 i = u₁.conf.val (J.out i) := by
    unfold point
    split_ifs
    · rw [Complex.ofReal_zero,zero_pow (NeZero.ne r),zero_mul,add_zero]
    · rw [add_zero]
  rwa [e] at this

theorem gap_ne {i j : Fin n} (h : i ≠ j) (hij : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    u₁.conf.val (J.out j) - u₁.conf.val (J.out i) ≠ 0 :=
  sub_ne_zero.mpr fun e => J.out_ne h hij (u₁.conf.property e).symm

theorem shift_tendsto {i j : Fin n} (h : i ≠ j) (hij : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    Tendsto (fun ε : ℝ => J.shift u₁ u₂ ε i j) (𝓝[>] 0) (𝓝 1) := by
  have := ((J.point_tendsto u₁ u₂ j).sub (J.point_tendsto u₁ u₂ i)).div_const
    (u₁.conf.val (J.out j) - u₁.conf.val (J.out i))
  rwa [div_self (J.gap_ne u₁ h hij)] at this

theorem root_tendsto (i j : Fin n) :
    Tendsto (fun ε : ℝ => J.root u₁ u₂ ε i j) (𝓝[>] 0) (𝓝 (u₁.w (J.out i) (J.out j))) := by
  unfold root
  by_cases hij : i ∈ run n a s ∧ j ∈ run n a s
  · simp only [ite_eq_left hij]
    rw [J.out_same hij.1 hij.2,u₁.diag]
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have c : Continuous fun ε : ℝ => (ε : ℂ) * u₂.w (J.into i) (J.into j) := by fun_prop
    have := c.tendsto 0
    rwa [Complex.ofReal_zero,zero_mul] at this
  · simp only [ite_eq_right hij]
    by_cases h : i = j
    · subst h
      simp only [u₁.diag,zero_mul]
      exact tendsto_const_nhds
    have c : ContinuousAt (fun z : ℂ => Complex.exp (Complex.log z / r)) 1 :=
      Complex.continuous_exp.continuousAt.comp
        ((continuousAt_clog Complex.one_mem_slitPlane).div_const _)
    have := (c.tendsto.comp (J.shift_tendsto u₁ u₂ h hij)).const_mul (u₁.w (J.out i) (J.out j))
    rwa [Complex.log_one,zero_div,Complex.exp_zero,mul_one] at this

theorem root_pow {ε : ℝ} {i j : Fin n} (h : i < j)
    (ne : J.point u₁ u₂ ε j - J.point u₁ u₂ ε i ≠ 0) :
    J.root u₁ u₂ ε i j ^ r = J.point u₁ u₂ ε j - J.point u₁ u₂ ε i := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  unfold root
  split_ifs with hij
  · rw [mul_pow,← u₂.conf_sub (J.into_lt h hij.1 hij.2).le]
    unfold point
    rw [ite_eq_left hij.1,ite_eq_left hij.2,J.out_same hij.1 hij.2]
    ring
  · have g := J.gap_ne u₁ h.ne hij
    rw [mul_pow,← u₁.conf_sub (J.out_lt h hij).le,← Complex.exp_nat_mul,mul_div_cancel₀ _ hr,shift,
      Complex.exp_log (div_ne_zero ne g),mul_div_cancel₀ _ g]

theorem root_symm (ε : ℝ) (i j : Fin n) : J.root u₁ u₂ ε i j = J.root u₁ u₂ ε j i := by
  have e : J.shift u₁ u₂ ε i j = J.shift u₁ u₂ ε j i := by
    unfold shift
    rw [← neg_sub (J.point u₁ u₂ ε i),← neg_sub (u₁.conf.val (J.out i)),neg_div_neg_eq]
  unfold root
  rw [e,u₁.symm,u₂.symm]
  exact if_congr and_comm rfl rfl

theorem root_diag (ε : ℝ) (i : Fin n) : J.root u₁ u₂ ε i i = 0 := by
  unfold root
  rw [u₁.diag,u₂.diag,mul_zero,zero_mul,ite_self]

theorem point_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
    J.point u₁ u₂ ε j - J.point u₁ u₂ ε i ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun ε q => absurd h q
  by_cases hij : i ∈ run n a s ∧ j ∈ run n a s
  · filter_upwards [self_mem_nhdsWithin] with ε hε _
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    unfold point
    rw [ite_eq_left hij.1,ite_eq_left hij.2,J.out_same hij.1 hij.2,add_sub_add_left_eq_sub,← mul_sub]
    exact mul_ne_zero (pow_ne_zero r hε')
      (sub_ne_zero.mpr fun e => J.into_ne h hij.1 hij.2 (u₂.conf.property e).symm)
  · have t := (J.point_tendsto u₁ u₂ j).sub (J.point_tendsto u₁ u₂ i)
    filter_upwards [t.eventually (isOpen_ne.mem_nhds (J.gap_ne u₁ h hij))] with ε hε _
    exact hε

/-- The approximating open spheres. -/
theorem approach : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : Roots n r, ∀ i j, u.w i j = J.root u₁ u₂ ε i j := by
  filter_upwards [J.point_ne u₁ u₂] with ε h
  let x : Conf n := ⟨J.point u₁ u₂ ε,fun i j e => by
    by_contra q
    exact h i j q (sub_eq_zero.mpr e.symm)⟩
  exact ⟨Roots.over x (J.root u₁ u₂ ε) (J.root_symm u₁ u₂ ε) (J.root_diag u₁ u₂ ε)
    fun i j hij => J.root_pow u₁ u₂ hij (h i j hij.ne),fun _ _ => rfl⟩

/-- The ratios converge to the ones of the glued sphere. -/
theorem limit : Tendsto (fun ε : ℝ => (fun i j k =>
      ((J.root u₁ u₂ ε i j / J.root u₁ u₂ ε i k : ℂ) : OnePoint ℂ) : Ratios n)) (𝓝[>] 0)
    (𝓝 (J.ratio u₁.ratio u₂.ratio)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  have coe := (OnePoint.continuous_coe (X := ℂ))
  by_cases hik : i = k
  · subst hik
    simp only [J.root_diag,div_zero]
    have e : J.ratio u₁.ratio u₂.ratio i j i = ((0 : ℂ) : OnePoint ℂ) := by
      unfold ratio
      by_cases h₁ : i ∈ run n a s ∧ i ∈ run n a s
      · rw [ite_eq_left h₁,ite_eq_left rfl]
        split_ifs
        · change ((_ / _ : ℂ) : OnePoint ℂ) = _
          rw [u₂.diag,div_zero]
        · rfl
      · rw [ite_eq_right h₁]
        change ((_ / _ : ℂ) : OnePoint ℂ) = _
        rw [u₁.diag,div_zero]
    rw [e]
    exact tendsto_const_nhds
  by_cases h : i ∈ run n a s ∧ k ∈ run n a s
  · by_cases hj : j ∈ run n a s
    · have e : J.ratio u₁.ratio u₂.ratio i j k =
          ((u₂.w (J.into i) (J.into j) / u₂.w (J.into i) (J.into k) : ℂ) : OnePoint ℂ) := by
        unfold ratio
        rw [ite_eq_left h,ite_eq_left hj]
        rfl
      rw [e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      unfold root
      rw [ite_eq_left ⟨h.1,hj⟩,ite_eq_left h,mul_div_mul_left _ _ hε']
    · have e : J.ratio u₁.ratio u₂.ratio i j k = OnePoint.infty := by
        unfold ratio
        rw [ite_eq_left h,ite_eq_right hj,ite_eq_right hik]
      have nz : u₁.w (J.out i) (J.out j) ≠ 0 :=
        u₁.ne _ _ (J.out_ne (fun q => hj (q ▸ h.1)) fun q => hj q.2)
      have z : u₁.w (J.out i) (J.out k) = 0 := by rw [J.out_same h.1 h.2,u₁.diag]
      have t := (quot_continuousAt (a := u₁.w (J.out i) (J.out j)) (b := 0) (Or.inl nz)).tendsto
      have t' := (J.root_tendsto u₁ u₂ i j).prodMk_nhds (J.root_tendsto u₁ u₂ i k)
      rw [z] at t'
      have q := t.comp t'
      rw [e]
      change Tendsto _ _ (𝓝 (quot _ 0)) at q
      rw [quot,ite_eq_left rfl] at q
      refine q.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      have nk : J.root u₁ u₂ ε i k ≠ 0 := by
        unfold root
        rw [ite_eq_left h]
        exact mul_ne_zero hε' (u₂.ne _ _ (J.into_ne hik h.1 h.2))
      exact quot_of_ne nk
  · have e : J.ratio u₁.ratio u₂.ratio i j k =
        ((u₁.w (J.out i) (J.out j) / u₁.w (J.out i) (J.out k) : ℂ) : OnePoint ℂ) := by
      unfold ratio
      rw [ite_eq_right h]
      rfl
    rw [e]
    exact (coe.tendsto _).comp ((J.root_tendsto u₁ u₂ i j).div (J.root_tendsto u₁ u₂ i k)
      (u₁.ne _ _ (J.out_ne hik h)))

theorem ratio_stable : J.ratio u₁.ratio u₂.ratio ∈ stable n r := by
  refine mem_closure_of_tendsto (J.limit u₁ u₂) ?_
  filter_upwards [J.approach u₁ u₂] with ε h
  obtain ⟨u,hu⟩ := h
  refine ⟨u,funext fun i => funext fun j => funext fun k => ?_⟩
  change ((u.w i j / u.w i k : ℂ) : OnePoint ℂ) = _
  rw [hu,hu]

end Approach

section Graft
variable [NeZero r]

/-- The glued stable sphere. -/
def graft (y₁ : Stable t r) (y₂ : Stable s r) : Stable n r := ⟨J.ratio y₁.val y₂.val,by
  have h := map_mem_closure₂ (f := J.ratio) J.ratio_continuous y₁.property y₂.property
    (u := stable n r) (by
      rintro _ ⟨u₁,rfl⟩ _ ⟨u₂,rfl⟩
      exact J.ratio_stable u₁ u₂)
  rwa [stable,closure_closure] at h⟩

theorem graft_val (y₁ : Stable t r) (y₂ : Stable s r) :
    (J.graft y₁ y₂).val = J.ratio y₁.val y₂.val := rfl

theorem graft_continuous : Continuous fun p : Stable t r × Stable s r => J.graft p.1 p.2 :=
  Continuous.subtype_mk (J.ratio_continuous.comp (f := fun p : Stable t r × Stable s r =>
    (p.1.val,p.2.val)) (by fun_prop)) _

/-- The glued cluster is collapsed. -/
theorem graft_collapsed (y₁ : Stable t r) (y₂ : Stable s r) :
    Collapsed (J.graft y₁ y₂) (run n a s) := by
  intro i hi j hj k hk
  change J.ratio _ _ i j k = _
  unfold ratio
  rw [ite_eq_right fun q => hk q.2,J.out_same hi hj]
  exact stable_zero y₁ _ _

/-- A cluster of the outer sphere remains collapsed. -/
theorem graft_outer {y₁ : Stable t r} {I : Set (Fin t)} (h : Collapsed y₁ I) (y₂ : Stable s r) :
    Collapsed (J.graft y₁ y₂) (J.out ⁻¹' I) := by
  intro i hi j hj k hk
  change J.ratio _ _ i j k = _
  unfold ratio
  rw [ite_eq_right fun q => hk (by
    change J.out k ∈ I
    rw [J.out_same q.2 q.1]
    exact hi)]
  exact h _ hi _ hj _ hk

/-- A cluster of the inner sphere remains collapsed. -/
theorem graft_inner (y₁ : Stable t r) {y₂ : Stable s r} {I : Set (Fin s)} (h : Collapsed y₂ I) :
    Collapsed (J.graft y₁ y₂) {i | i ∈ run n a s ∧ J.into i ∈ I} := by
  intro i hi j hj k hk
  change J.ratio _ _ i j k = _
  unfold ratio
  by_cases hk' : k ∈ run n a s
  · rw [ite_eq_left ⟨hi.1,hk'⟩,ite_eq_left hj.1]
    exact h _ hi.2 _ hj.2 _ fun q => hk ⟨hk',q⟩
  · rw [ite_eq_right fun q => hk' q.2,J.out_same hi.1 hj.1]
    exact stable_zero y₁ _ _

end Graft

section Chamber
variable [NeZero r] {u₁ : Roots t r} {u₂ : Roots s r}

/-- Gluing small positive spheres into positive spheres gives positive spheres. -/
theorem approach_positive (h₁ : Positive u₁) (h₂ : Positive u₂) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ u : Roots n r, Positive u ∧ ∀ i j, u.w i j = J.root u₁ u₂ ε i j := by
  obtain ⟨x₁,m₁,e₁⟩ := h₁.marks
  obtain ⟨x₂,m₂,e₂⟩ := h₂.marks
  let x (ε : ℝ) (i : Fin n) : ℝ :=
    x₁ (J.out i) + if i ∈ run n a s then ε ^ r * x₂ (J.into i) else 0
  have hx (ε : ℝ) (i : Fin n) : J.point u₁ u₂ ε i = x ε i := by
    change u₁.conf.val _ + _ = ((x₁ (J.out i) + _ : ℝ) : ℂ)
    rw [e₁]
    split_ifs
    · rw [e₂]
      push_cast
      ring
    · push_cast
      ring
  have real (i j : Fin n) (hij : i < j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < (J.root u₁ u₂ ε i j).re ∧ (J.root u₁ u₂ ε i j).im = 0 := by
    by_cases h : i ∈ run n a s ∧ j ∈ run n a s
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      obtain ⟨p,q⟩ := h₂ _ _ (J.into_lt hij h.1 h.2)
      unfold root
      rw [ite_eq_left h,Complex.re_ofReal_mul,Complex.im_ofReal_mul,q,mul_zero]
      exact ⟨mul_pos hε' p,rfl⟩
    · have lt := J.out_lt hij h
      have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < x ε j - x ε i := by
        have t := (J.point_tendsto u₁ u₂ j).sub (J.point_tendsto u₁ u₂ i)
        have t' := (Complex.continuous_re.tendsto _).comp t
        rw [e₁,e₁,← Complex.ofReal_sub,Complex.ofReal_re] at t'
        filter_upwards [t'.eventually (lt_mem_nhds (sub_pos.mpr (m₁ lt)))] with ε hε
        change 0 < (J.point u₁ u₂ ε j - J.point u₁ u₂ ε i).re at hε
        rwa [hx,hx,← Complex.ofReal_sub,Complex.ofReal_re] at hε
      filter_upwards [pos,(J.root_tendsto u₁ u₂ i j).eventually (arg_clopen (r := r) (h₁ _ _ lt)),
        J.point_ne u₁ u₂] with ε a b c
      refine b _ a ?_
      rw [J.root_pow u₁ u₂ hij (c i j hij.ne),hx,hx,Complex.ofReal_sub]
  filter_upwards [J.approach u₁ u₂,eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun h => real i j h] with ε h k
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun i j hij => ?_,hu⟩
  rw [hu]
  exact k i j hij

theorem graft_chamber {y₁ : Stable t r} {y₂ : Stable s r} (h₁ : y₁ ∈ chamber t r)
    (h₂ : y₂ ∈ chamber s r) : J.graft y₁ y₂ ∈ chamber n r := by
  have h := map_mem_closure₂ (f := J.graft) J.graft_continuous h₁ h₂ (u := chamber n r) (by
    rintro _ ⟨u₁,p₁,rfl⟩ _ ⟨u₂,p₂,rfl⟩
    -- the open spheres which approximate the glued one
    rw [chamber,closure_subtype]
    refine mem_closure_of_tendsto (J.limit u₁ u₂) ?_
    filter_upwards [J.approach_positive p₁ p₂] with ε h
    obtain ⟨u,hu,e⟩ := h
    refine ⟨u.toStable,⟨u,hu,rfl⟩,funext fun i => funext fun j => funext fun k => ?_⟩
    change ((u.w i j / u.w i k : ℂ) : OnePoint ℂ) = _
    rw [e,e])
  rwa [chamber_closed.closure_eq] at h

end Chamber
end Join

/-- Every set of consecutive marks collapses at some point of the chamber. -/
theorem exists_collapsed {m l t r : ℕ} [NeZero r] (h : l+t ≤ m) (ht : 1 ≤ t) :
    ∃ y ∈ chamber m r, Collapsed y (run m l t) := by
  have J : Join (m-t+1) t m l := ⟨by omega,by omega,ht⟩
  obtain ⟨y₁,h₁⟩ := (chamber_connected (m := m-t+1) (r := r)).nonempty
  obtain ⟨y₂,h₂⟩ := (chamber_connected (m := t) (r := r)).nonempty
  exact ⟨J.graft y₁ y₂,J.graft_chamber h₁ h₂,J.graft_collapsed y₁ y₂⟩

end LeanK6.PeriodMaps.Spheres
end
