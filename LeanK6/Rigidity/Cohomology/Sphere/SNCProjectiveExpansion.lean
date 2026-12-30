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

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Finite analytic jets of distinct marks in a punctured parameter
disk, with analytic, uniformly bounded Taylor remainders. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Filter Set Metric
open scoped Topology BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 140000
set_option linter.unusedSectionVars false

variable {I : Type*}

def Separated (x : I → ℂ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[≠] (0 : ℂ), Pairwise (fun i j => x i t ≠ x j t)

theorem separated_iff (x : I → ℂ → ℂ) :
    Separated x ↔ ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : ℂ) r,
      t ≠ 0 → Pairwise (fun i j => x i t ≠ x j t) := by
  unfold Separated
  rw [eventually_nhdsWithin_iff]
  exact Metric.mem_nhds_iff

theorem peel {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f t = f 0 + t * h t := by
  let w : ℂ → ℂ := fun t => f t - f 0
  have hw : AnalyticAt ℂ w 0 := hf.sub analyticAt_const
  by_cases hz : ∀ᶠ t in 𝓝 (0 : ℂ), w t = 0
  · refine ⟨0,analyticAt_const,?_⟩
    filter_upwards [hz] with t ht
    change f t - f 0 = 0 at ht
    simpa using! sub_eq_zero.mp ht
  · obtain ⟨n,u,hu,nonzero,e⟩ := hw.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have npos : 0 < n := by
      by_contra! h
      have eq := e.self_of_nhds
      rw [Nat.eq_zero_of_le_zero h,pow_zero,one_smul] at eq
      exact nonzero (eq.symm.trans (sub_self _))
    let h (t : ℂ) := t^(n-1) * u t
    refine ⟨h,(analyticAt_id.pow _).mul hu,?_⟩
    filter_upwards [e] with t ht
    change f t - f 0 = (t-0)^n • u t at ht
    rw [sub_zero,smul_eq_mul] at ht
    have p : t * h t = t^n * u t := by
      unfold h
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel npos]
    rw [p]
    linear_combination ht

def jet (n : ℕ) (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑ j ∈ Finset.range n, a j * t^j

theorem truncation {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ (a : ℕ → ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f t = jet n a t + t^n * g t := by
  classical
  induction n with
  | zero => exact ⟨0,f,hf,Eventually.of_forall fun t => by simp [jet]⟩
  | succ n ih =>
    obtain ⟨a,g,hg,e⟩ := ih
    obtain ⟨h,hh,d⟩ := peel hg
    let b := Function.update a n (g 0)
    refine ⟨b,h,hh,?_⟩
    filter_upwards [e,d] with t r s
    have hjet : jet n b t = jet n a t := by
      unfold jet
      apply Finset.sum_congr rfl
      intro j hj
      rw [show b j = a j from Function.update_of_ne (Finset.mem_range.mp hj).ne _ _]
    rw [r,s,show jet (n+1) b t = jet n b t + b n * t^n from Finset.sum_range_succ _ _,
      hjet]
    simp only [b,Function.update_self,pow_succ]
    ring

theorem differing_order {x : I → ℂ → ℂ} (an : ∀i, AnalyticAt ℂ (x i) 0)
    (sep : Separated x) {i j : I} (h : i ≠ j) :
    ∃ n : ℕ, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), x i t - x j t = t^n * u t := by
  have hw : AnalyticAt ℂ (fun t => x i t - x j t) 0 := (an i).sub (an j)
  have non : ¬∀ᶠ t in 𝓝 (0 : ℂ), x i t - x j t = 0 := by
    intro he
    have no : ∀ᶠ t in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,sep] with t e S
      exact (S h) (sub_eq_zero.mp e)
    exact (show (𝓝[≠] (0:ℂ)) ≠ ⊥ from NeBot.ne inferInstance) (eventually_false_iff_eq_bot.mp no)
  obtain ⟨n,u,hu,hn,e⟩ := hw.exists_eventuallyEq_pow_smul_nonzero_iff.mpr non
  exact ⟨n,u,hu,hn,by simpa only [sub_zero,smul_eq_mul] using! e⟩

variable [Fintype I]

theorem finiteTaylor (x : I → ℂ → ℂ) (an : ∀i, AnalyticAt ℂ (x i) 0) (sep : Separated x) :
    ∃ (N : ℕ) (a : I → ℕ → ℂ) (g : I → ℂ → ℂ) (r C : ℝ),
      0 < r ∧ 0 ≤ C ∧
      (∀ i j, i ≠ j → ∃ n ≤ N, a i n ≠ a j n) ∧
      (∀ i, AnalyticAt ℂ (g i) 0 ∧ ContinuousOn (g i) (ball (0 : ℂ) r)) ∧
      ∀ i t, t ∈ ball (0 : ℂ) r →
        ‖g i t‖ ≤ C ∧ x i t = jet (N+1) (a i) t + t^(N+1) * g i t := by
  classical
  have frame (p : I × I) : ∃ (d : ℕ) (u : ℂ → ℂ), p.1 ≠ p.2 →
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), x p.1 t - x p.2 t = t^d * u t := by
    by_cases h : p.1 = p.2
    · exact ⟨0,0,fun hh => (hh h).elim⟩
    · obtain ⟨d,u,hu,hn,e⟩ := differing_order an sep h
      exact ⟨d,u,fun _ => ⟨hu,hn,e⟩⟩
  choose d u fact using frame
  let N := Finset.univ.sup d
  choose a g hg eq using fun i => truncation (an i) (N+1)
  have apart (i j : I) (h : i ≠ j) : ∃ n ≤ N, a i n ≠ a j n := by
    by_contra! same
    have high : ∀ᶠ t in 𝓝 (0 : ℂ), x i t - x j t = t^(N+1) * (g i t - g j t) := by
      filter_upwards [eq i,eq j] with t ei ej
      have ejt : jet (N+1) (a i) t = jet (N+1) (a j) t := by
        unfold jet
        apply Finset.sum_congr rfl
        intro n hn
        rw [same n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
      rw [ei,ej,ejt]
      ring
    obtain ⟨hu,nonzero,low⟩ := fact (i,j) h
    have le : d (i,j) ≤ N := Finset.le_sup (f:=d) (Finset.mem_univ _)
    have mpos : 0 < N+1-d (i,j) := by omega
    let H (t : ℂ) := t^(N+1-d (i,j)) * (g i t - g j t)
    have hH : AnalyticAt ℂ H 0 := (analyticAt_id.pow _).mul ((hg i).sub (hg j))
    have suff : u (i,j) =ᶠ[𝓝[≠] (0 : ℂ)] H := by
      filter_upwards [low.filter_mono nhdsWithin_le_nhds,high.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t el eh hn
      apply mul_left_cancel₀ (pow_ne_zero (d (i,j)) (show t ≠ 0 from hn))
      unfold H
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (le.trans (Nat.le_succ N))]
      exact el.symm.trans eh
    have at_zero := ((hu.frequently_eq_iff_eventually_eq hH).mp suff.frequently).self_of_nhds
    apply nonzero
    simpa [H,zero_pow mpos.ne'] using! at_zero
  let b (i : I) : ℝ := ‖g i 0‖ + 1
  let C : ℝ := ∑ i, b i
  have bn (i : I) : 0 ≤ b i := by
    exact add_nonneg (norm_nonneg _) zero_le_one
  have hb (i : I) : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g i t‖ < b i :=
    (hg i).continuousAt.norm.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
  have big : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, (‖g i t‖ < b i) ∧ AnalyticAt ℂ (g i) t ∧
      x i t = jet (N+1) (a i) t + t^(N+1) * g i t := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [hb i,(hg i).eventually_analyticAt,eq i] with t u v w
    exact ⟨u,v,w⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp big
  refine ⟨N,a,g,r,C,hr,Finset.sum_nonneg fun i _ => bn i,apart,?_,?_⟩
  · exact fun i => ⟨hg i,fun t ht => ((sub ht i).2.1).continuousAt.continuousWithinAt⟩
  · intro i t ht
    have cb : b i ≤ C := Finset.single_le_sum (fun j _ => bn j) (Finset.mem_univ i)
    exact ⟨((sub ht i).1.le).trans cb,(sub ht i).2.2⟩

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end

/-! A single Möbius coordinate makes all meromorphic marks analytic
at the central point. The old point at infinity becomes the zero mark. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Filter Set Metric
open scoped Topology BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

theorem normalizePole {x : ℂ → ℂ} (hx : MeromorphicAt x 0) :
    ∃ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 0 ∧ (m = 0 ∨ u 0 ≠ 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), u t = t^m * x t := by
  obtain ⟨n,h⟩ := hx
  let w (t : ℂ) := t^n * x t
  have hw : AnalyticAt ℂ w 0 := by simpa only [w,sub_zero,smul_eq_mul] using! h
  by_cases hz : ∀ᶠ t in 𝓝 (0 : ℂ), w t = 0
  · refine ⟨0,0,analyticAt_const,Or.inl rfl,?_⟩
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    have nx : x t = 0 :=
      (mul_eq_zero.mp ht).resolve_left (pow_ne_zero n (show t ≠ 0 from hn))
    simp [nx]
  · obtain ⟨k,g,hg,nonzero,e⟩ := hw.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have eq' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t^n * x t = t^k * g t := by
      simpa only [w,sub_zero,smul_eq_mul] using! e.filter_mono nhdsWithin_le_nhds
    by_cases le : n ≤ k
    · refine ⟨0,fun t => t^(k-n)*g t,(analyticAt_id.pow _).mul hg,Or.inl rfl,?_⟩
      filter_upwards [eq',self_mem_nhdsWithin] with t et tn
      rw [pow_zero,one_mul]
      apply mul_left_cancel₀ (pow_ne_zero n (show t ≠ 0 from tn))
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le le,et]
    · refine ⟨n-k,g,hg,Or.inr nonzero,?_⟩
      filter_upwards [eq',self_mem_nhdsWithin] with t et tn
      apply mul_left_cancel₀ (pow_ne_zero k (show t ≠ 0 from tn))
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_of_not_ge le),et]

/-- The affine expression of the projective change w ↦ 1/(w-c). -/
def mobius (c w : ℂ) : ℂ := (w-c)⁻¹

/-- The same change in the source chart u=1/w at the old infinity. -/
def atInfinity (c u : ℂ) : ℂ := u/(1-c*u)

theorem atInfinity_agrees (c u : ℂ) (hu : u ≠ 0) (_h : 1-c*u ≠ 0) :
    atInfinity c u = mobius c u⁻¹ := by
  have e : u⁻¹-c = (1-c*u)/u := by field_simp
  rw [atInfinity,mobius,e,inv_div]

theorem derivative_mobius (c w : ℂ) (h : w ≠ c) :
    HasDerivAt (mobius c) (-(mobius c w)^2) w := by
  simpa [mobius, div_eq_mul_inv, inv_pow] using!
    (((hasDerivAt_id w).sub_const c).inv (sub_ne_zero.mpr h))

theorem derivative_atInfinity (c : ℂ) :
    HasDerivAt (atInfinity c) 1 0 := by
  have h := (hasDerivAt_const (x:=(0:ℂ)) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).const_mul c)
  simpa [atInfinity] using! (hasDerivAt_id (0:ℂ)).div h (by simp : 1-c*0 ≠ 0)

variable {I : Type*} [Fintype I]

structure Gauged (x : I → ℂ → ℂ) where
  c : ℂ
  mark : Option I → ℂ → ℂ
  analytic : ∀ i, AnalyticAt ℂ (mark i) 0
  infinity : mark none = 0
  formula : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, x i t ≠ c ∧ mark (some i) t = mobius c (x i t)
  separated : Separated mark

theorem gauge_meromorphic (x : I → ℂ → ℂ) (mer : ∀ i, MeromorphicAt (x i) 0)
    (sep : Separated x) : Nonempty (Gauged x) := by
  classical
  choose m u hu mzero rep using fun i => normalizePole (mer i)
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => u i 0)).exists_notMem
  let d (i : I) (t : ℂ) := u i t-c*t^(m i)
  have hd (i : I) : AnalyticAt ℂ (d i) 0 :=
    (hu i).sub (analyticAt_const.mul (analyticAt_id.pow _))
  have d0 (i : I) : d i 0 ≠ 0 := by
    rcases mzero i with h|h
    · unfold d
      rw [h,pow_zero,mul_one]
      exact sub_ne_zero.mpr fun e => hc ⟨i,e⟩
    · by_cases h' : m i = 0
      · unfold d
        rw [h',pow_zero,mul_one]
        exact sub_ne_zero.mpr fun e => hc ⟨i,e⟩
      · change u i 0 - c * 0^(m i) ≠ 0
        simpa [zero_pow h'] using! h
  let z (i : I) (t : ℂ) := t^(m i)/d i t
  let mark : Option I → ℂ → ℂ := fun i => i.elim 0 z
  have form_i (i : I) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), x i t ≠ c ∧ z i t = mobius c (x i t) := by
    have nz : ∀ᶠ t in 𝓝 (0 : ℂ), d i t ≠ 0 :=
      (hd i).continuousAt.eventually (eventually_ne_nhds (d0 i))
    filter_upwards [rep i,nz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t e hn ht
    have ed : d i t = t^(m i)*(x i t-c) := by
      unfold d
      rw [e]
      ring
    have hxc : x i t ≠ c := by
      intro h
      rw [ed,h,sub_self,mul_zero] at hn
      exact hn rfl
    refine ⟨hxc,?_⟩
    change t^(m i)/d i t = (x i t-c)⁻¹
    rw [ed]
    field_simp [pow_ne_zero (m i) (show t ≠ 0 from ht),sub_ne_zero.mpr hxc]
  have form : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, x i t ≠ c ∧ mark (some i) t = mobius c (x i t) :=
    Filter.eventually_all.mpr form_i
  refine ⟨⟨c,mark,?_,rfl,form,?_⟩⟩
  · intro i
    cases i with
    | none => exact analyticAt_const
    | some i => exact (analyticAt_id.pow _).div (hd i) (d0 i)
  · unfold Separated at *
    filter_upwards [form,sep] with t f h
    have hn (i : I) : mark (some i) t ≠ 0 :=
      (f i).2.symm ▸ inv_ne_zero (sub_ne_zero.mpr (f i).1)
    intro i j ij hij
    cases i with
    | none =>
      cases j with
      | none => exact ij rfl
      | some j => exact hn j hij.symm
    | some i =>
      cases j with
      | none => exact hn i hij
      | some j =>
        rw [(f i).2,(f j).2] at hij
        have u : x i t-c = x j t-c := inv_injective hij
        exact h (fun e => ij (congrArg some e)) (by linear_combination u)

variable {x : I → ℂ → ℂ} (A : Gauged x)

def Gauged.moveFrame (v : Option I → ℂ → ℂ) : Option I → ℂ → ℂ
  | none => v none
  | some i => fun t => -(A.mark (some i) t)^2 * v (some i) t

theorem Gauged.frames_meromorphic (v : Option I → ℂ → ℂ)
    (h : ∀ i, MeromorphicAt (v i) 0) : ∀ i, MeromorphicAt (A.moveFrame v i) 0 := by
  intro i
  cases i with
  | none => exact h none
  | some i => exact (((A.analytic (some i)).pow 2).neg.meromorphicAt).mul (h (some i))

theorem Gauged.frames_nonzero (v : Option I → ℂ → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, v i t ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, A.moveFrame v i t ≠ 0 := by
  filter_upwards [h,A.formula] with t hv hf
  intro i
  cases i with
  | none => exact hv none
  | some i =>
    change -(A.mark (some i) t)^2 * v (some i) t ≠ 0
    rw [(hf i).2]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr (hf i).1)))) (hv (some i))

theorem Gauged.frames_differential :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, HasDerivAt (mobius A.c) (-(A.mark (some i) t)^2) (x i t) := by
  filter_upwards [A.formula] with t ht
  intro i
  rw [(ht i).2]
  exact derivative_mobius A.c (x i t) (ht i).1

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end

/-! Finite contact orders and Taylor data on the same projective chart. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Set Filter Metric
open scoped Topology BigOperators
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false

theorem least_degree (a b : ℕ → ℂ) {N : ℕ} (h : ∃ k ≤ N, a k ≠ b k) :
    ∃ k ≤ N, a k ≠ b k ∧ ∀ j < k, a j = b j := by
  classical
  have ex : ∃ k, a k ≠ b k := by obtain ⟨k,_,e⟩ := h; exact ⟨k,e⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex,?_⟩
  · obtain ⟨k,hk,e⟩ := h
    exact (Nat.find_min' ex e).trans hk
  · intro j hj
    exact not_not.mp (Nat.find_min ex hj)

variable {I : Type*} [Fintype I] {x : I → ℂ → ℂ}

theorem Gauged.nearby (A : Gauged x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      Pairwise (fun i j => A.mark i t ≠ A.mark j t) ∧
        ∀ i, x i t ≠ A.c ∧ A.mark (some i) t = mobius A.c (x i t) := by
  have h := (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), Pairwise (fun i j => A.mark i t ≠ A.mark j t)
    from A.separated).and A.formula
  rw [eventually_nhdsWithin_iff] at h
  exact Metric.mem_nhds_iff.mp h

structure ExpansionData {J : Type*} (z : J → ℂ → ℂ) where
  degree : ℕ
  coeff : J → ℕ → ℂ
  remainder : J → ℂ → ℂ
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  first (i j : J) (h : i ≠ j) :
    ∃ n ≤ degree, coeff i n ≠ coeff j n ∧ ∀ k < n, coeff i k = coeff j k
  regular i : AnalyticAt ℂ (remainder i) 0 ∧ ContinuousOn (remainder i) (ball (0 : ℂ) radius)
  formula i t (h : t ∈ ball (0 : ℂ) radius) :
    ‖remainder i t‖ ≤ bound ∧ z i t = jet (degree+1) (coeff i) t + t^(degree+1)*remainder i t

theorem taylor_data (z : I → ℂ → ℂ) (an : ∀ i, AnalyticAt ℂ (z i) 0) (sep : Separated z) :
    Nonempty (ExpansionData z) := by
  obtain ⟨N,a,g,r,C,hr,hC,e,reg,eq⟩ := finiteTaylor z an sep
  exact ⟨⟨N,a,g,r,C,hr,hC,fun i j ne => least_degree (a i) (a j) (e i j ne),reg,eq⟩⟩

theorem projective_taylor (x : I → ℂ → ℂ) (mer : ∀i, MeromorphicAt (x i) 0)
    (sep : Separated x) : ∃ A : Gauged x, Nonempty (ExpansionData A.mark) := by
  obtain ⟨A⟩ := gauge_meromorphic x mer sep
  exact ⟨A,taylor_data A.mark A.analytic A.separated⟩

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end
