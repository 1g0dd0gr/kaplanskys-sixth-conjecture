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

public import LeanK6.Rigidity.SphereActions.Fractions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

@[expose] public section

set_option autoImplicit false

/-! §4.1. The root charts of the moduli of stable spheres. The coordinates
are the ratios of every gap to the next larger one, and the equation of
the boundary is the product of these coordinates. The roots of the
intervals are recovered from the coordinates by branches of the r-th root
of sums of r-th powers which do not vanish at the center. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Finset

/-- The quotient of two numbers as a point of the Riemann sphere. -/
def quot (a b : ℂ) : OnePoint ℂ := if b = 0 then OnePoint.infty else ((a / b : ℂ) : OnePoint ℂ)

theorem quot_of_ne {a b : ℂ} (h : b ≠ 0) : quot a b = ((a / b : ℂ) : OnePoint ℂ) := ite_eq_right h

theorem quot_continuousAt {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ContinuousAt (fun x : ℂ × ℂ => quot x.1 x.2) (a,b) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := h.resolve_right (fun q => q rfl)
    change Filter.Tendsto _ _ (𝓝 (quot a 0))
    rw [quot,ite_eq_left rfl,OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-,hK⟩
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    have ev : ∀ᶠ x : ℂ × ℂ in 𝓝 (a,0), ‖x.2‖ * (|R| + 1) < ‖x.1‖ := by
      have c₁ : Continuous fun x : ℂ × ℂ => ‖x.2‖ * (|R| + 1) := by fun_prop
      have c₂ : Continuous fun x : ℂ × ℂ => ‖x.1‖ := by fun_prop
      refine (isOpen_lt c₁ c₂).mem_nhds ?_
      change ‖(0 : ℂ)‖ * (|R| + 1) < ‖a‖
      rw [norm_zero,zero_mul]
      exact norm_pos_iff.mpr ha
    filter_upwards [ev] with x hx
    by_cases hz : x.2 = 0
    · right
      rw [quot,ite_eq_left hz]
      rfl
    · left
      rw [quot_of_ne hz]
      refine ⟨_,fun hm => ?_,rfl⟩
      have h₁ := hR _ hm
      have h₂ : 0 < ‖x.2‖ := norm_pos_iff.mpr hz
      rw [norm_div,div_le_iff₀ h₂] at h₁
      have h₃ := le_abs_self R
      nlinarith
  · have e : (fun x : ℂ × ℂ => quot x.1 x.2) =ᶠ[𝓝 (a,b)]
        fun x => ((x.1 / x.2 : ℂ) : OnePoint ℂ) := by
      have : ∀ᶠ x : ℂ × ℂ in 𝓝 (a,b), x.2 ≠ 0 :=
        continuous_snd.continuousAt.eventually_ne hb
      filter_upwards [this] with x hx
      exact quot_of_ne hx
    refine ContinuousAt.congr ?_ e.symm
    exact OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_fst.div continuousAt_snd hb)

theorem Roots.w_min_max {m r : ℕ} (u : Roots m r) (i j : Fin m) :
    u.w (min i j) (max i j) = u.w i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,u.symm]

/-- The choices for a chart: an order of the gaps and branches of the
roots of the intervals. -/
structure Frame (n r : ℕ) where
  order : Fin (n+1) → ℕ
  inj : Function.Injective order
  root : Fin (n+2) → Fin (n+2) → OpenPartialHomeomorph ℂ ℂ
  pow : ∀ i j z, root i j z = z ^ r
  zero : ∀ i j, (0 : ℂ) ∉ (root i j).source
  one : ∀ k : Fin (n+1), (1 : ℂ) ∈ (root k.castSucc k.succ).source
  smooth : ∀ i j, ∀ z ∈ (root i j).target, ContDiffAt ℂ ⊤ (root i j).symm z

namespace Frame
variable {n r : ℕ} (c : Frame n r)

/-- The largest gap. -/
def peak : Fin (n+1) := top c.order 0 (Fin.last (n+1))

theorem all_gaps (k : Fin (n+1)) : k ∈ gaps 0 (Fin.last (n+1)) :=
  mem_gaps.mpr ⟨Nat.zero_le _,k.isLt⟩

theorem peak_le (k : Fin (n+1)) : c.order k ≤ c.order c.peak :=
  le_top c.order (Fin.last_pos : (0 : Fin (n+2)) < Fin.last (n+1)) (all_gaps k)

theorem peak_above (k : Fin (n+1)) : Above c.order c.peak k := fun l _ => c.peak_le l

/-- The sum of the powers of the gaps of an interval. -/
def total (i j : Fin (n+2)) (t : Fin (n+1) → ℂ) : ℂ :=
  ∑ k ∈ gaps i j, climb c.order t (top c.order i j) k ^ r

theorem climb_continuous (b a : Fin (n+1)) :
    Continuous fun t : Fin (n+1) → ℂ => climb c.order t b a :=
  continuous_finsetProd _ fun k _ => continuous_apply k

theorem total_continuous (i j : Fin (n+2)) : Continuous (c.total i j) :=
  continuous_finsetSum _ fun _ _ => (c.climb_continuous _ _).pow r

/-- The domain of the coordinates. -/
def domain : Set (Fin (n+1) → ℂ) := {t | ∀ i j, i < j → c.total i j t ∈ (c.root i j).target}

theorem domain_open : IsOpen c.domain := by
  have e : c.domain = ⋂ i, ⋂ j, ⋂ (_ : i < j), {t | c.total i j t ∈ (c.root i j).target} := by
    ext y
    simp only [domain,Set.mem_setOf_eq,Set.mem_iInter]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => (c.root i j).open_target.preimage (c.total_continuous i j)

/-- The root of an interval divided by its largest gap. -/
def branch (i j : Fin (n+2)) (t : Fin (n+1) → ℂ) : ℂ := (c.root i j).symm (c.total i j t)

variable {c} {t : Fin (n+1) → ℂ} (ht : t ∈ c.domain)
include ht

theorem branch_mem {i j : Fin (n+2)} (h : i < j) : c.branch i j t ∈ (c.root i j).source :=
  (c.root i j).map_target (ht i j h)

theorem branch_ne {i j : Fin (n+2)} (h : i < j) : c.branch i j t ≠ 0 := by
  intro e
  have := branch_mem ht h
  rw [e] at this
  exact c.zero i j this

theorem branch_pow {i j : Fin (n+2)} (h : i < j) : c.branch i j t ^ r = c.total i j t := by
  rw [← c.pow i j]
  exact (c.root i j).right_inv (ht i j h)

theorem branch_continuousAt {i j : Fin (n+2)} (h : i < j) : ContinuousAt (c.branch i j) t :=
  ((c.root i j).continuousAt_symm (ht i j h)).comp (c.total_continuous i j).continuousAt

theorem branch_gap (k : Fin (n+1)) : c.branch k.castSucc k.succ t = 1 := by
  have h : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have g : gaps k.castSucc k.succ = {k} := by
    ext l
    rw [mem_gaps,mem_singleton,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    omega
  have tk : top c.order k.castSucc k.succ = k := by
    have := top_mem c.order h
    rwa [g,mem_singleton] at this
  have e : c.total k.castSucc k.succ t = c.root k.castSucc k.succ 1 := by
    rw [total,g,sum_singleton,tk,climb_self,one_pow,c.pow,one_pow]
  rw [branch,e]
  exact (c.root _ _).left_inv (c.one k)

omit ht

variable (c) in
/-- The root of the interval from a to b divided by the largest gap of the
interval from i to j. -/
def size (i j a b : Fin (n+2)) (t : Fin (n+1) → ℂ) : ℂ :=
  climb c.order t (top c.order i j) (top c.order a b) * c.branch a b t

include ht

theorem size_continuousAt {a b : Fin (n+2)} (i j : Fin (n+2)) (h : a < b) :
    ContinuousAt (c.size i j a b) t :=
  (c.climb_continuous _ _).continuousAt.mul (branch_continuousAt ht h)

theorem size_self {i j : Fin (n+2)} (h : i < j) : c.size i j i j t ≠ 0 := by
  rw [size,climb_self,one_mul]
  exact branch_ne ht h

theorem size_pow {i j a b : Fin (n+2)} (hi : i ≤ a) (h : a < b) (hb : b ≤ j) :
    c.size i j a b t ^ r = ∑ k ∈ gaps a b, climb c.order t (top c.order i j) k ^ r := by
  have hij : i < j := hi.trans_lt (h.trans_le hb)
  have m := top_mem c.order h
  have sub : top c.order a b ∈ gaps i j := by
    rw [mem_gaps] at m ⊢
    have h₁ : i.val ≤ a.val := hi
    have h₂ : b.val ≤ j.val := hb
    omega
  rw [size,mul_pow,branch_pow ht h,total,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_pow,climb_mul t (top_above c.order h hk) (le_top c.order hij sub)]

theorem gaps_split {i k j : Fin (n+2)} (hi : i ≤ k) (hj : k ≤ j) (f : Fin (n+1) → ℂ) :
    ∑ l ∈ gaps i j, f l = ∑ l ∈ gaps i k, f l + ∑ l ∈ gaps k j, f l := by
  have h₁ : i.val ≤ k.val := hi
  have h₂ : k.val ≤ j.val := hj
  rw [← sum_union]
  · refine sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    rw [mem_union,mem_gaps,mem_gaps,mem_gaps]
    omega
  · rw [disjoint_left]
    intro l a b
    rw [mem_gaps] at a b
    omega

/-- Of two roots with one mark in common, one does not vanish. -/
theorem size_or {i j k : Fin (n+2)} (hk : i < k) (hj : k < j) :
    c.size i j i k t ≠ 0 ∨ c.size i j k j t ≠ 0 := by
  have hr : r ≠ 0 := by
    rintro rfl
    have q := branch_pow ht hk
    have q' := branch_pow ht hj
    have q'' := branch_pow ht (hk.trans hj)
    simp only [pow_zero,total] at q q' q''
    rw [gaps_split ht hk.le hj.le,← q,← q'] at q''
    norm_num at q''
  by_contra hc
  push Not at hc
  have e := size_pow ht le_rfl (hk.trans hj) le_rfl
  rw [gaps_split ht hk.le hj.le,← size_pow ht le_rfl hk hj.le,← size_pow ht hk.le hj le_rfl,
    hc.1,hc.2,zero_pow hr,add_zero] at e
  exact pow_ne_zero r (size_self ht (hk.trans hj)) e

omit ht

variable (c) in
/-- The ratios of the roots with given coordinates. -/
def point (t : Fin (n+1) → ℂ) : Ratios (n+2) := fun i j k =>
  if i = j ∨ i = k then ((0 : ℂ) : OnePoint ℂ) else
    quot (c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) t)
      (c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t)

include ht in
theorem point_or {i j k : Fin (n+2)} (hj : i ≠ j) (hk : i ≠ k) :
    c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) t ≠ 0 ∨
      c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t ≠ 0 := by
  rcases lt_or_gt_of_ne hj with a | a <;> rcases lt_or_gt_of_ne hk with b | b
  · rcases le_total j k with e | e
    · right
      rw [min_eq_left (le_min a.le b.le),max_eq_right (le_max_of_le_left a.le),max_eq_right e,
        min_eq_left b.le,max_eq_right b.le]
      exact size_self ht b
    · left
      rw [min_eq_left (le_min a.le b.le),max_eq_right (le_max_of_le_left a.le),max_eq_left e,
        min_eq_left a.le,max_eq_right a.le]
      exact size_self ht a
  · have e : k ≤ j := (b.trans a).le
    rw [min_eq_right e,max_eq_left e,min_eq_right b.le,max_eq_right a.le,min_eq_left a.le,
      max_eq_left b.le]
    exact (size_or ht b a).symm
  · have e : j ≤ k := (a.trans b).le
    rw [min_eq_left e,max_eq_right e,min_eq_right a.le,max_eq_right b.le,min_eq_left b.le,
      max_eq_left a.le]
    exact size_or ht a b
  · rcases le_total j k with e | e
    · left
      rw [min_eq_left e,max_eq_right e,min_eq_right a.le,max_eq_left b.le,max_eq_left a.le]
      exact size_self ht a
    · right
      rw [min_eq_right e,max_eq_left e,min_eq_right b.le,max_eq_left a.le,max_eq_left b.le]
      exact size_self ht b

theorem min_lt_max' {i j : Fin (n+2)} (h : i ≠ j) : min i j < max i j := min_lt_max.mpr h

include ht in
theorem point_continuousAt : ContinuousAt c.point t := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => ?_
  by_cases h : i = j ∨ i = k
  · have : (fun t => c.point t i j k) = fun _ => ((0 : ℂ) : OnePoint ℂ) :=
      funext fun t => ite_eq_left h
    rw [this]
    exact continuousAt_const
  · have : (fun t => c.point t i j k) = fun t =>
        quot (c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) t)
          (c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t) :=
      funext fun t => ite_eq_right h
    rw [this]
    push Not at h
    exact (quot_continuousAt (point_or ht h.1 h.2)).comp
      (f := fun t => (c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) t,
        c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t))
      ((size_continuousAt ht _ _ (min_lt_max' h.1)).prodMk
        (size_continuousAt ht _ _ (min_lt_max' h.2)))

theorem climb_ne (hz : ∀ k, t k ≠ 0) (b a : Fin (n+1)) : climb c.order t b a ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => hz k

theorem size_factor {i j a b : Fin (n+2)} (hi : i ≤ a) (h : a < b) (hb : b ≤ j) :
    c.size 0 (Fin.last (n+1)) a b t =
      climb c.order t c.peak (top c.order i j) * c.size i j a b t := by
  have hij : i < j := hi.trans_lt (h.trans_le hb)
  have m := top_mem c.order h
  have sub : top c.order a b ∈ gaps i j := by
    rw [mem_gaps] at m ⊢
    have h₁ : i.val ≤ a.val := hi
    have h₂ : b.val ≤ j.val := hb
    omega
  change climb c.order t c.peak (top c.order a b) * _ = _ * (_ * _)
  rw [climb_mul t (top_above c.order hij sub) (c.peak_le _),mul_assoc]

/-- The roots with given nonzero coordinates. -/
def roots [NeZero r] (ht : t ∈ c.domain) (hz : ∀ k, t k ≠ 0) : Roots (n+2) r where
  w i j := if i = j then 0 else c.size 0 (Fin.last (n+1)) (min i j) (max i j) t
  symm i j := by
    by_cases h : i = j
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),min_comm,max_comm]
  diag i := ite_eq_left rfl
  ne i j h := by
    rw [ite_eq_right h]
    exact mul_ne_zero (climb_ne hz _ _) (branch_ne ht (min_lt_max' h))
  add i k j hi hj := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [ite_eq_left rfl,zero_pow (NeZero.ne r),zero_add]
    rcases hj.eq_or_lt with rfl | hj
    · rw [ite_eq_left (rfl : k = k),zero_pow (NeZero.ne r),add_zero]
    have hij := hi.trans hj
    rw [ite_eq_right hi.ne,ite_eq_right hj.ne,ite_eq_right hij.ne,min_eq_left hi.le,
      max_eq_right hi.le,min_eq_left hj.le,max_eq_right hj.le,min_eq_left hij.le,max_eq_right hij.le,
      size_pow ht (Fin.zero_le _) hi (Fin.le_last _),size_pow ht (Fin.zero_le _) hj (Fin.le_last _),
      size_pow ht (Fin.zero_le _) hij (Fin.le_last _),gaps_split ht hi.le hj.le]

theorem roots_w [NeZero r] (ht : t ∈ c.domain) (hz : ∀ k, t k ≠ 0) {i j : Fin (n+2)} (h : i < j) :
    (roots ht hz).w i j = climb c.order t c.peak (top c.order i j) * c.branch i j t := by
  change (if i = j then 0 else c.size 0 (Fin.last (n+1)) (min i j) (max i j) t) = _
  rw [ite_eq_right h.ne,min_eq_left h.le,max_eq_right h.le]
  rfl

theorem ratio_roots [NeZero r] (ht : t ∈ c.domain) (hz : ∀ k, t k ≠ 0) :
    (roots ht hz).ratio = c.point t := by
  funext i j k
  change (((if i = j then 0 else c.size 0 (Fin.last (n+1)) (min i j) (max i j) t) /
    (if i = k then 0 else c.size 0 (Fin.last (n+1)) (min i k) (max i k) t) : ℂ) : OnePoint ℂ) = _
  by_cases h : i = j ∨ i = k
  · rw [point,ite_eq_left h]
    rcases h with h | h
    · rw [ite_eq_left h,zero_div]
    · rw [ite_eq_left h,div_zero]
  · rw [point,ite_eq_right h]
    push Not at h
    have a := size_factor (c := c) (t := t) (i := min i (min j k)) (j := max i (max j k))
      (a := min i j) (b := max i j) (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
      (min_lt_max' h.1) (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
    have b := size_factor (c := c) (t := t) (i := min i (min j k)) (j := max i (max j k))
      (a := min i k) (b := max i k) (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))
      (min_lt_max' h.2) (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
    have nz : c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t ≠ 0 :=
      mul_ne_zero (climb_ne hz _ _) (branch_ne ht (min_lt_max' h.2))
    rw [ite_eq_right h.1,ite_eq_right h.2,quot_of_ne nz,a,b,
      mul_div_mul_left _ _ (climb_ne hz _ _)]

/-- The points with nonzero coordinates are dense. -/
theorem nonzero_dense : Dense {t : Fin (n+1) → ℂ | ∀ k, t k ≠ 0} := by
  have e : {t : Fin (n+1) → ℂ | ∀ k, t k ≠ 0} = Set.univ.pi fun _ => ({0}ᶜ : Set ℂ) := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_imp_iff,Set.mem_compl_iff,
      Set.mem_singleton_iff]
  rw [e]
  exact dense_pi _ fun _ _ => dense_compl_singleton 0

theorem agree_coord {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f g : (Fin (n+1) → ℂ) → Z}
    (hf : ∀ t ∈ c.domain, ContinuousAt f t) (hg : ∀ t ∈ c.domain, ContinuousAt g t)
    (h : ∀ t ∈ c.domain, (∀ k, t k ≠ 0) → f t = g t) (ht : t ∈ c.domain) : f t = g t := by
  let D : Set (Fin (n+1) → ℂ) := c.domain ∩ {t | ∀ k, t k ≠ 0}
  have cl : t ∈ closure D := nonzero_dense.open_subset_closure_inter c.domain_open ht
  have ne : Filter.NeBot (𝓝[D] t) := mem_closure_iff_nhdsWithin_neBot.mp cl
  have e : f =ᶠ[𝓝[D] t] g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h s hs.1 hs.2
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf t ht).tendsto.mono_left nhdsWithin_le_nhds)
    ((hg t ht).tendsto.mono_left nhdsWithin_le_nhds) e

theorem point_stable [NeZero r] (ht : t ∈ c.domain) : c.point t ∈ stable (n+2) r := by
  let D : Set (Fin (n+1) → ℂ) := c.domain ∩ {t | ∀ k, t k ≠ 0}
  have cl : t ∈ closure D := nonzero_dense.open_subset_closure_inter c.domain_open ht
  refine closure_mono ?_ ((point_continuousAt ht).continuousWithinAt.mem_closure_image cl)
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨roots hs.1 hs.2,ratio_roots hs.1 hs.2⟩

section Forward
variable (c)

theorem ne_peak {b a : Fin (n+1)} (h : Next c.order b a) : a ≠ c.peak := by
  rintro rfl
  exact h.1 (c.inj (le_antisymm (c.peak_le b) h.2.1.le))

/-- The next larger gap. -/
def parent (a : Fin (n+1)) : Fin (n+1) :=
  if h : a = c.peak then a else (exists_next c.peak_le h).choose

theorem parent_next {a : Fin (n+1)} (h : a ≠ c.peak) : Next c.order (c.parent a) a := by
  rw [parent,dite_eq_right h]
  exact (exists_next c.peak_le h).choose_spec

theorem parent_eq {b a : Fin (n+1)} (h : Next c.order b a) : c.parent a = b := by
  have h' := c.parent_next (c.ne_peak h)
  exact c.inj (le_antisymm (h'.2.2 b h.2.1 h.1) (h.2.2 _ h'.2.1 h'.1))

/-- The interval spanned by a gap and the next larger one. -/
def left (a : Fin (n+1)) : Fin (n+2) := (min a (c.parent a)).castSucc
def right (a : Fin (n+1)) : Fin (n+2) := (max a (c.parent a)).succ

theorem left_lt (a : Fin (n+1)) : c.left a < c.right a := by
  have h : (min a (c.parent a)).val ≤ (max a (c.parent a)).val :=
    Fin.le_def.mp ((min_le_left _ _).trans (le_max_left _ _))
  rw [left,right,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
  omega

theorem span_gaps (a k : Fin (n+1)) :
    k ∈ gaps (c.left a) (c.right a) ↔ min a (c.parent a) ≤ k ∧ k ≤ max a (c.parent a) := by
  rw [mem_gaps,left,right,Fin.val_castSucc,Fin.val_succ,Fin.le_def,Fin.le_def]
  omega

theorem self_span (a : Fin (n+1)) : a ∈ gaps (c.left a) (c.right a) :=
  (c.span_gaps a a).mpr ⟨min_le_left _ _,le_max_left _ _⟩

theorem parent_span (a : Fin (n+1)) : c.parent a ∈ gaps (c.left a) (c.right a) :=
  (c.span_gaps a _).mpr ⟨min_le_right _ _,le_max_right _ _⟩

theorem span_top {a : Fin (n+1)} (h : a ≠ c.peak) :
    top c.order (c.left a) (c.right a) = c.parent a := by
  refine top_eq (c.left_lt a) c.inj (c.parent_span a) fun k hk => ?_
  rw [span_gaps] at hk
  refine (c.parent_next h).2.1 k ?_
  rcases le_total a (c.parent a) with e | e
  · rw [min_eq_left e,max_eq_right e] at hk
    exact .inr hk
  · rw [min_eq_right e,max_eq_left e] at hk
    exact .inl hk

/-- The ratio of every gap to the next larger one. -/
def coord (v : Ratios (n+2)) : Fin (n+1) → ℂ := fun a =>
  if a = c.peak then 1 else
    share v (c.left a) (c.right a) a / share v (c.left a) (c.right a) (c.parent a)

theorem coord_ratio [NeZero r] (u : Roots (n+2) r) {a : Fin (n+1)} (h : a ≠ c.peak) :
    c.coord u.ratio a = u.w a.castSucc a.succ / u.w (c.parent a).castSucc (c.parent a).succ := by
  rw [coord,ite_eq_right h,share_ratio u (c.self_span a),share_ratio u (c.parent_span a),
    div_div_div_cancel_right₀ (u.ne _ _ (c.left_lt a).ne)]

theorem climb_coord [NeZero r] (u : Roots (n+2) r) {b a : Fin (n+1)} (h : Above c.order b a) :
    climb c.order (c.coord u.ratio) b a =
      u.w a.castSucc a.succ / u.w b.castSucc b.succ := by
  refine climb_ratio (g := fun a : Fin (n+1) => u.w a.castSucc a.succ) c.inj
    (fun a => u.ne _ _ Fin.castSucc_lt_succ.ne) (fun b a h => ?_) h
  rw [c.coord_ratio u (c.ne_peak h),c.parent_eq h]

theorem total_coord [NeZero r] (u : Roots (n+2) r) {i j : Fin (n+2)} (h : i < j) :
    c.total i j (c.coord u.ratio) =
      (u.w i j / u.w (top c.order i j).castSucc (top c.order i j).succ) ^ r := by
  rw [total,div_pow,← u.sum_gaps h.le,sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [c.climb_coord u (top_above c.order h hk),div_pow]

variable [NeZero r]

/-- The domain of the chart. -/
def region : Set (Stable (n+2) r) :=
  {v | Proper v.val ∧ ∀ i j, i < j →
    (share v.val i j (top c.order i j))⁻¹ ∈ (c.root i j).source}

variable {c} {v : Stable (n+2) r} (hv : v ∈ c.region)
include hv

theorem share_ne {i j : Fin (n+2)} (h : i < j) : share v.val i j (top c.order i j) ≠ 0 := by
  intro e
  have := hv.2 i j h
  rw [e,inv_zero] at this
  exact c.zero i j this

omit hv in
theorem region_open : IsOpen c.region := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have ev : ∀ᶠ w : Stable (n+2) r in 𝓝 v, ∀ i j, i < j →
      (share w.val i j (top c.order i j))⁻¹ ∈ (c.root i j).source := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun h => ?_
    exact ((share_continuousAt hv.1 (top_mem c.order h)).inv₀ (share_ne hv h)).eventually
      ((c.root i j).open_source.mem_nhds (hv.2 i j h))
  filter_upwards [proper_open.mem_nhds hv.1,ev] with w h₁ h₂
  exact ⟨h₁,h₂⟩

theorem coord_continuousAt : ContinuousAt (fun v : Stable (n+2) r => c.coord v.val) v := by
  refine continuousAt_pi.mpr fun a => ?_
  by_cases h : a = c.peak
  · have : (fun v : Stable (n+2) r => c.coord v.val a) = fun _ => 1 :=
      funext fun _ => ite_eq_left h
    rw [this]
    exact continuousAt_const
  · have : (fun v : Stable (n+2) r => c.coord v.val a) = fun v =>
        share v.val (c.left a) (c.right a) a / share v.val (c.left a) (c.right a) (c.parent a) :=
      funext fun _ => ite_eq_right h
    rw [this]
    refine (share_continuousAt hv.1 (c.self_span a)).div
      (share_continuousAt hv.1 (c.parent_span a)) ?_
    rw [← c.span_top h]
    exact share_ne hv (c.left_lt a)

theorem total_region {i j : Fin (n+2)} (h : i < j) :
    c.total i j (c.coord v.val) = c.root i j (share v.val i j (top c.order i j))⁻¹ := by
  rw [c.pow]
  refine agree (f := fun v : Stable (n+2) r => c.total i j (c.coord v.val))
    (g := fun v : Stable (n+2) r => (share v.val i j (top c.order i j))⁻¹ ^ r) c.region_open
    (fun v hv => (c.total_continuous i j).continuousAt.comp
      (f := fun v : Stable (n+2) r => c.coord v.val) (coord_continuousAt hv))
    (fun v hv => ((share_continuousAt hv.1 (top_mem c.order h)).inv₀ (share_ne hv h)).pow r)
    (fun u _ => ?_) hv
  change c.total i j (c.coord u.ratio) = (share u.ratio i j (top c.order i j))⁻¹ ^ r
  rw [c.total_coord u h,share_ratio u (top_mem c.order h),inv_div]

theorem coord_domain : c.coord v.val ∈ c.domain := fun i j h => by
  rw [total_region hv h]
  exact (c.root i j).map_source (hv.2 i j h)

theorem branch_coord {i j : Fin (n+2)} (h : i < j) :
    c.branch i j (c.coord v.val) = (share v.val i j (top c.order i j))⁻¹ := by
  rw [branch,total_region hv h]
  exact (c.root i j).left_inv (hv.2 i j h)

omit hv in
theorem size_coord {u : Roots (n+2) r} (hu : u.toStable ∈ c.region) {i j a b : Fin (n+2)}
    (hi : i ≤ a) (h : a < b) (hb : b ≤ j) :
    c.size i j a b (c.coord u.ratio) =
      u.w a b / u.w (top c.order i j).castSucc (top c.order i j).succ := by
  have g0 (a : Fin (n+1)) : u.w a.castSucc a.succ ≠ 0 := u.ne _ _ Fin.castSucc_lt_succ.ne
  have hij : i < j := hi.trans_lt (h.trans_le hb)
  have m := top_mem c.order h
  have sub : top c.order a b ∈ gaps i j := by
    rw [mem_gaps] at m ⊢
    have h₁ : i.val ≤ a.val := hi
    have h₂ : b.val ≤ j.val := hb
    omega
  have e : c.branch a b (c.coord u.ratio) = (share u.ratio a b (top c.order a b))⁻¹ :=
    branch_coord hu h
  rw [size,e,c.climb_coord u (top_above c.order hij sub),share_ratio u m,inv_div]
  have h₁ := g0 (top c.order a b)
  have h₂ := g0 (top c.order i j)
  field_simp

omit hv in
theorem point_coord_ratio {u : Roots (n+2) r} (hu : u.toStable ∈ c.region) :
    c.point (c.coord u.ratio) = u.ratio := by
  funext i j k
  by_cases h : i = j ∨ i = k
  · rw [point,ite_eq_left h]
    rcases h with rfl | rfl
    · rw [Roots.ratio,u.diag,zero_div]
    · rw [Roots.ratio,u.diag,div_zero]
  · rw [point,ite_eq_right h]
    push Not at h
    have g0 (a : Fin (n+1)) : u.w a.castSucc a.succ ≠ 0 := u.ne _ _ Fin.castSucc_lt_succ.ne
    rw [size_coord hu (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        (min_lt_max' h.1) (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))),
      size_coord hu (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))
        (min_lt_max' h.2) (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))),
      u.w_min_max,u.w_min_max,quot_of_ne (div_ne_zero (u.ne _ _ h.2) (g0 _)),
      div_div_div_cancel_right₀ (g0 _)]
    rfl

/-- The coordinates determine the stable sphere. -/
theorem point_coord : c.point (c.coord v.val) = v.val := by
  refine agree (f := fun v : Stable (n+2) r => c.point (c.coord v.val))
    (g := fun v : Stable (n+2) r => v.val) c.region_open
    (fun v hv => (point_continuousAt (coord_domain hv)).comp
      (f := fun v : Stable (n+2) r => c.coord v.val) (coord_continuousAt hv))
    (fun v _ => continuous_subtypeVal.continuousAt) (fun u hu => point_coord_ratio hu) hv

end Forward

end Frame
end LeanK6.PeriodMaps.Spheres
end
