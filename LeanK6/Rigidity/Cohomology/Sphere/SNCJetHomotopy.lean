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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.SNCProjectiveExpansion
public import LeanK6.Rigidity.FramedBraids.Lifts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Deforming analytic marked configurations to their finite Taylor
jets. The homotopy is uniform in the interpolation parameter. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Set Filter Metric
open scoped Topology BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

def jetTail (N n : ℕ) (a : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N+1), if n ≤ k then a k * t^(k-n) else 0

theorem jetTail_factor {N n : ℕ} (a : ℕ → ℂ) (h : ∀ j<n, a j=0) (t : ℂ) :
    jet (N+1) a t = t^n * jetTail N n a t := by
  unfold jet jetTail
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hnk : n ≤ k
  · rw [ite_eq_left hnk,←mul_assoc,mul_comm (t^n) (a k),mul_assoc,←pow_add,Nat.add_sub_of_le hnk]
  · simp [h k (Nat.lt_of_not_ge hnk)]

theorem jetTail_zero {N n : ℕ} (a : ℕ → ℂ) (h : n ≤ N) :
    jetTail N n a 0 = a n := by
  unfold jetTail
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk nk
    by_cases le : n ≤ k
    · have hn : k-n ≠ 0 := by omega
      simp [zero_pow hn]
    · simp [ite_eq_right le]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim

theorem jetTail_continuous (N n : ℕ) (a : ℕ → ℂ) : Continuous (jetTail N n a) := by
  unfold jetTail
  apply continuous_finsetSum
  intro k hk
  split_ifs
  · fun_prop
  · exact continuous_const

theorem jet_sub (n : ℕ) (a b : ℕ → ℂ) (t : ℂ) :
    jet n a t - jet n b t = jet n (fun j => a j-b j) t := by
  unfold jet
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact (sub_mul _ _ _).symm

variable {I : Type*} {z : I → ℂ → ℂ} (T : ExpansionData z)

def ExpansionData.interpolate (i : I) (u : ℝ) (t : ℂ) : ℂ :=
  jet (T.degree+1) (T.coeff i) t + (u:ℂ)*t^(T.degree+1)*T.remainder i t

theorem ExpansionData.interpolate_zero (i : I) (t : ℂ) :
    T.interpolate i 0 t = jet (T.degree+1) (T.coeff i) t := by
  simp [ExpansionData.interpolate]

theorem ExpansionData.interpolate_one (i : I) {t : ℂ} (h : t ∈ ball (0:ℂ) T.radius) :
    T.interpolate i 1 t = z i t := by
  simpa [ExpansionData.interpolate] using! (T.formula i t h).2.symm

theorem ExpansionData.localPair (i j : I) (ne : i ≠ j) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ u ∈ Icc (0:ℝ) 1, T.interpolate i u t ≠ T.interpolate j u t := by
  obtain ⟨n,hn,hneq,agree⟩ := T.first i j ne
  let a (k : ℕ) := T.coeff i k - T.coeff j k
  let c := a n
  have c0 : c ≠ 0 := sub_ne_zero.mpr hneq
  let q := jetTail T.degree n a
  let R (t : ℂ) := t^(T.degree+1-n) * (T.remainder i t - T.remainder j t)
  have q0 : q 0 = c := jetTail_zero a hn
  have mpos : 0 < T.degree+1-n := by omega
  have R0 : R 0 = 0 := by simp [R,zero_pow mpos.ne']
  have Rcont : ContinuousAt R 0 := by
    apply (continuous_id.pow _).continuousAt.mul
    exact (T.regular i).1.continuousAt.sub (T.regular j).1.continuousAt
  have h : ContinuousAt (fun t => ‖q t-c‖+‖R t‖) 0 :=
    (((jetTail_continuous _ _ _).continuousAt.sub continuousAt_const).norm).add Rcont.norm
  have v : ‖q 0-c‖+‖R 0‖ < ‖c‖ := by
    simp [q0,R0,norm_pos_iff.mpr c0]
  have ev : ∀ᶠ t in 𝓝 (0:ℂ), ‖q t-c‖+‖R t‖ < ‖c‖ :=
    h.eventually (isOpen_Iio.mem_nhds v)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ev ht
  intro u hu he
  have fac : jet (T.degree+1) (T.coeff i) t - jet (T.degree+1) (T.coeff j) t = t^n * q t := by
    rw [jet_sub]
    exact jetTail_factor a (fun k hk => sub_eq_zero.mpr (agree k hk)) t
  have exp : t^n*t^(T.degree+1-n) = t^(T.degree+1) := by
    rw [←pow_add,Nat.add_sub_of_le (hn.trans (Nat.le_succ _))]
  have df : T.interpolate i u t - T.interpolate j u t = t^n*(q t+(u:ℂ)*R t) := by
    unfold ExpansionData.interpolate R
    calc
      _ = (jet (T.degree+1) (T.coeff i) t - jet (T.degree+1) (T.coeff j) t) +
          (u:ℂ)*t^(T.degree+1)*(T.remainder i t-T.remainder j t) := by ring
      _ = _ := by rw [fac,←exp]; ring
  rw [he,sub_self] at df
  have he' := (mul_eq_zero.mp df.symm).resolve_left (pow_ne_zero n (show t ≠ 0 from ht))
  have e : (q t-c)+(u:ℂ)*R t = -c := by linear_combination he'
  have nu : ‖(u:ℂ)‖ ≤ 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1] using! hu.2
  have nm : ‖(u:ℂ)*R t‖ ≤ ‖R t‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) nu
  have tri := (norm_add_le (q t-c) ((u:ℂ)*R t)).trans (add_le_add le_rfl nm)
  rw [e,norm_neg] at tri
  exact (not_lt_of_ge tri) ev

def ExpansionData.Valid (r : ℝ) : Prop :=
  0 < r ∧ r ≤ T.radius ∧ ∀ t ∈ ball (0:ℂ) r, t ≠ 0 →
    ∀ u ∈ Icc (0:ℝ) 1, Pairwise fun i j => T.interpolate i u t ≠ T.interpolate j u t

theorem ExpansionData.linearHomotopy [Fintype I] : ∃ r : ℝ, T.Valid r := by
  have ev : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, i ≠ j →
      ∀ u ∈ Icc (0:ℝ) 1, T.interpolate i u t ≠ T.interpolate j u t := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i=j
    · exact Eventually.of_forall fun _ a => (a h).elim
    · exact (T.localPair i j h).mono fun _ a _ => a
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp ev
  let r := min s T.radius
  refine ⟨r,lt_min hs T.radius_pos,min_le_right _ _,?_⟩
  intro t ht ht0 u hu i j h
  exact hs' (ball_subset_ball (min_le_left _ _) ht) ht0 i j h u hu

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end


/-!
The collision-free interpolation gives a continuous homotopy of ordered framed
configurations.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Set Filter Metric
open scoped Topology BigOperators unitInterval
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

def parameterSet (r : ℝ) : Set ℂ := ball 0 r ∩ {0}ᶜ
abbrev Parameter (r : ℝ) := ↥(parameterSet r)

theorem jet_continuous (n : ℕ) (a : ℕ → ℂ) : Continuous (jet n a) := by
  unfold jet
  apply continuous_finsetSum
  intro k hk
  fun_prop

variable {J : Type*} {z : J → ℂ → ℂ} (T : ExpansionData z)

theorem ExpansionData.valid_mono {s r : ℝ} (v : T.Valid r) (hs : 0 < s) (le : s ≤ r) :
    T.Valid s :=
  ⟨hs,le.trans v.2.1,fun t ht ne => v.2.2 t (ball_subset_ball le ht) ne⟩

theorem ExpansionData.interpolate_continuous {r : ℝ} (le : r ≤ T.radius) (i : J) :
    Continuous (fun w : I × Parameter r => T.interpolate i w.1.val w.2.val) := by
  let t (w : I × Parameter r) := w.2.val
  have ct : Continuous t := continuous_subtypeVal.comp continuous_snd
  have cp : Continuous (fun w : I × Parameter r => (w.1.val:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
  have g : Continuous (fun w : I × Parameter r => T.remainder i (t w)) :=
    (T.regular i).2.comp_continuous ct (fun w => ball_subset_ball le w.2.property.1)
  exact ((jet_continuous _ _).comp ct).add ((cp.mul (ct.pow _)).mul g)

variable {n : ℕ} (e : Fin n ≃ J) {r : ℝ} (valid : T.Valid r)
  (frames : C(Parameter r,Frames n))

def ExpansionData.framedPoint (w : I × Parameter r) : Ordered n :=
  (⟨fun i => T.interpolate (e i) w.1.val w.2.val,by
    intro i j h
    by_contra hn
    exact (valid.2.2 _ w.2.property.1 w.2.property.2 w.1.val w.1.property
      (fun eq => hn (e.injective eq))) h⟩, frames w.2)

def ExpansionData.framedDeform : C(I × Parameter r, Ordered n) :=
  ⟨T.framedPoint e valid frames,
    ((continuous_pi fun i => T.interpolate_continuous valid.2.1 (e i)).subtype_mk
      (fun w => (T.framedPoint e valid frames w).1.property)).prodMk
      (frames.continuous.comp continuous_snd)⟩

def ExpansionData.framedJet : C(Parameter r,Ordered n) :=
  (T.framedDeform e valid frames).comp ⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩

def ExpansionData.framedMark : C(Parameter r,Ordered n) :=
  (T.framedDeform e valid frames).comp ⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩

def ExpansionData.framedHomotopy :
    ContinuousMap.Homotopy (T.framedJet e valid frames) (T.framedMark e valid frames) where
  toContinuousMap := T.framedDeform e valid frames
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem ExpansionData.framedJet_position (t : Parameter r) (i : Fin n) :
    ((T.framedJet e valid frames t).1).val i = jet (T.degree+1) (T.coeff (e i)) t.val :=
  T.interpolate_zero (e i) t.val

theorem ExpansionData.framedMark_position (t : Parameter r) (i : Fin n) :
    ((T.framedMark e valid frames t).1).val i = z (e i) t.val :=
  T.interpolate_one (e i) (ball_subset_ball valid.2.1 t.property.1)

theorem ExpansionData.framedHomotopy_frames (w : I × Parameter r) :
    (T.framedHomotopy e valid frames w).2 = frames w.2 := rfl

variable [Fintype J]

theorem frame_neighborhood (f : J → ℂ → ℂ) (mer : ∀i, MeromorphicAt (f i) 0)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i, f i t ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ parameterSet R, ∀ i, AnalyticAt ℂ (f i) t ∧ f i t ≠ 0 := by
  have ev : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i, AnalyticAt ℂ (f i) t ∧ f i t ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [(mer i).eventually_analyticAt,ne] with t u v
    exact ⟨u,v i⟩
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨R,hR,le⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨R,hR,fun _ h => le h.1 h.2⟩

theorem ExpansionData.framed_of_meromorphic (f : J → ℂ → ℂ) (mer : ∀i, MeromorphicAt (f i) 0)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i, f i t ≠ 0) :
    ∃ (s : ℝ) (valid' : T.Valid s) (read : C(Parameter s,Frames n)),
      (∀ t i, (read t i).val = f (e i) t.val) ∧
        Nonempty (ContinuousMap.Homotopy (T.framedJet e valid' read) (T.framedMark e valid' read)) := by
  obtain ⟨r,vr⟩ := T.linearHomotopy
  obtain ⟨R,hR,U⟩ := frame_neighborhood f mer ne
  let s := min r R
  let vs : T.Valid s := T.valid_mono vr (lt_min vr.1 hR) (min_le_left _ _)
  have V (x : Parameter s) : x.val ∈ parameterSet R :=
    ⟨ball_subset_ball (min_le_right _ _) x.property.1,x.property.2⟩
  let read : C(Parameter s,Frames n) :=
    ⟨fun t i => ⟨f (e i) t.val,(U _ (V t) (e i)).2⟩,continuous_pi fun i =>
      (continuous_iff_continuousAt.mpr fun t =>
        (U _ (V t) (e i)).1.continuousAt.comp continuous_subtypeVal.continuousAt).subtype_mk _⟩
  exact ⟨s,vs,read,fun _ _ => rfl,⟨T.framedHomotopy e vs read⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end

/-! The finite Taylor coefficients are unique. In particular a
stationary zero marking stays fixed throughout the interpolation. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Set Filter Metric
open scoped Topology BigOperators
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

theorem jet_unique {N : ℕ} {a b : ℕ → ℂ} {g h : ℂ → ℂ}
    (cg : ContinuousAt g 0) (ch : ContinuousAt h 0)
    (e : ∀ᶠ t in 𝓝 (0:ℂ), jet (N+1) a t+t^(N+1)*g t = jet (N+1) b t+t^(N+1)*h t) :
    ∀ n≤N, a n=b n := by
  classical
  intro k hk
  by_contra hne
  obtain ⟨n,hn,nonzero,agree⟩ := least_degree a b ⟨k,hk,hne⟩
  let d (j : ℕ) := a j-b j
  let R (t : ℂ) := jetTail N n d t+t^(N+1-n)*(g t-h t)
  have q : ContinuousAt R 0 :=
    (jetTail_continuous _ _ _).continuousAt.add ((continuous_id.pow _).continuousAt.mul (cg.sub ch))
  have near : R =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (0:ℂ)) := by
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ex ht
    apply mul_left_cancel₀ (pow_ne_zero n (show t ≠ 0 from ht))
    have frac := jetTail_factor (N:=N) d (fun j hj => sub_eq_zero.mpr (agree j hj)) t
    have pw : t^n*t^(N+1-n) = t^(N+1) := by
      rw [←pow_add,Nat.add_sub_of_le (hn.trans (Nat.le_succ _))]
    change t^n*R t = t^n*0
    unfold R
    rw [mul_add,←frac,←mul_assoc,pw,←jet_sub,mul_zero]
    linear_combination ex
  have ez : R 0 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq q.continuousWithinAt continuousAt_const.continuousWithinAt near
  have hp : 0 < N+1-n := by omega
  have : a n-b n=0 := by simpa [R,jetTail_zero d hn,d,zero_pow hp.ne'] using! ez
  exact nonzero (sub_eq_zero.mp this)

variable {J : Type*} {z : J → ℂ → ℂ} (T : ExpansionData z)

theorem ExpansionData.fixed_zero_coeff (i : J) (hz : z i = 0) :
    ∀ n≤T.degree, T.coeff i n = 0 := by
  refine jet_unique (a:=T.coeff i) (b:=0) (g:=T.remainder i) (h:=0)
    (T.regular i).1.continuousAt continuousAt_const ?_
  filter_upwards [ball_mem_nhds (0:ℂ) T.radius_pos] with t ht
  have h := (T.formula i t ht).2
  rw [hz,Pi.zero_apply] at h
  simpa [jet] using! h.symm

theorem ExpansionData.fixed_zero (i : J) (hz : z i = 0) (u : ℝ) {t : ℂ}
    (ht : t ∈ ball (0:ℂ) T.radius) (ht0 : t ≠ 0) : T.interpolate i u t = 0 := by
  have a := T.fixed_zero_coeff i hz
  have hjet : jet (T.degree+1) (T.coeff i) t = 0 := by
    unfold jet
    apply Finset.sum_eq_zero
    intro k hk
    rw [a k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),zero_mul]
  have f := (T.formula i t ht).2
  rw [hz,Pi.zero_apply,hjet,zero_add] at f
  have g : T.remainder i t = 0 :=
    (mul_eq_zero.mp f.symm).resolve_left (pow_ne_zero _ ht0)
  simp [ExpansionData.interpolate,hjet,g]

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end
