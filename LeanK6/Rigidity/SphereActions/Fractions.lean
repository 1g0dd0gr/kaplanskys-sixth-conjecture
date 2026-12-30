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

public import LeanK6.Rigidity.SphereActions.Model
public import LeanK6.Rigidity.SphereActions.Priority
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option autoImplicit false

/-! §4.1. Near a stable sphere whose clusters are intervals, the ratio of
the roots of two nested intervals is a finite number. In every interval
some gap between consecutive marks has a nonzero ratio to the whole
interval, and the gaps can be ordered so that this holds for the largest
gap of every interval at the same time. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Finset

/-- The finite value of a point of the Riemann sphere. -/
def value (x : OnePoint ℂ) : ℂ := x.elim 0 id

@[simp] theorem value_coe (z : ℂ) : value (z : OnePoint ℂ) = z := rfl

theorem coe_value {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : ((value x : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

theorem value_continuousAt {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : ContinuousAt value x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

variable {m r : ℕ}

/-- The ratios of nested intervals are finite. -/
def Proper (v : Ratios m) : Prop :=
  ∀ i k j, i ≤ k → k ≤ j → v i k j ≠ OnePoint.infty ∧ v j k i ≠ OnePoint.infty

theorem proper_of_planar {v : Ratios m} (h : v ∈ planar m) : Proper v := by
  intro i k j hk hj
  obtain ⟨⟨a,-,ha⟩,⟨b,-,hb⟩⟩ := h i k j hk hj
  exact ⟨ha ▸ OnePoint.coe_ne_infty a,hb ▸ OnePoint.coe_ne_infty b⟩

theorem proper_ratio (u : Roots m r) : Proper u.ratio :=
  fun _ _ _ _ _ => ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _⟩

theorem coord_continuous (i j k : Fin m) : Continuous fun v : Stable m r => v.val i j k :=
  (continuous_apply k).comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtypeVal))

theorem proper_open : IsOpen {v : Stable m r | Proper v.val} := by
  have e : {v : Stable m r | Proper v.val} = ⋂ i, ⋂ k, ⋂ j, ⋂ (_ : i ≤ k), ⋂ (_ : k ≤ j),
      ({v : Stable m r | v.val i k j ≠ OnePoint.infty} ∩ {v | v.val j k i ≠ OnePoint.infty}) := by
    ext y
    simp only [Proper,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_inter_iff]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => IsOpen.inter ?_ ?_
  · exact isOpen_compl_singleton.preimage (coord_continuous i k j)
  · exact isOpen_compl_singleton.preimage (coord_continuous j k i)

/-- Two functions which agree on the open spheres agree. -/
theorem agree {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f g : Stable m r → Z}
    {O : Set (Stable m r)} (hO : IsOpen O) (hf : ∀ v ∈ O, ContinuousAt f v)
    (hg : ∀ v ∈ O, ContinuousAt g v)
    (h : ∀ u : Roots m r, u.toStable ∈ O → f u.toStable = g u.toStable)
    {v : Stable m r} (hv : v ∈ O) : f v = g v := by
  let D : Set (Stable m r) := O ∩ Set.range (Roots.toStable (m := m) (r := r))
  have cl : v ∈ closure D := dense_open.open_subset_closure_inter hO hv
  have ne : Filter.NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.mp cl
  have e : f =ᶠ[𝓝[D] v] g := by
    filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨hx,⟨u,rfl⟩⟩
    exact h u hx
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf v hv).tendsto.mono_left nhdsWithin_le_nhds)
    ((hg v hv).tendsto.mono_left nhdsWithin_le_nhds) e

/-- The root of a pair of marks divided by the root of a larger interval. -/
def part (v : Ratios m) (i j a b : Fin m) : ℂ := value (v a b j) * value (v j a i)

theorem part_ratio (u : Roots m r) {i j a b : Fin m} (hi : i ≤ a) (hab : a < b) (hb : b ≤ j) :
    part u.ratio i j a b = u.w a b / u.w i j := by
  have h₁ : u.w a j ≠ 0 := u.ne _ _ (hab.trans_le hb).ne
  have h₂ : u.w i j ≠ 0 := u.ne _ _ (hi.trans_lt (hab.trans_le hb)).ne
  change (u.w a b / u.w a j) * (u.w j a / u.w j i) = _
  rw [u.symm j a,u.symm j i]
  field_simp

theorem part_continuousAt {v : Stable m r} (hv : Proper v.val) {i j a b : Fin m}
    (hi : i ≤ a) (hab : a ≤ b) (hb : b ≤ j) :
    ContinuousAt (fun v : Stable m r => part v.val i j a b) v := by
  have h₁ : ContinuousAt (fun v : Stable m r => value (v.val a b j)) v :=
    (value_continuousAt (hv a b j hab hb).1).comp (f := fun v : Stable m r => v.val a b j)
      (coord_continuous a b j).continuousAt
  have h₂ : ContinuousAt (fun v : Stable m r => value (v.val j a i)) v :=
    (value_continuousAt (hv i a j hi (hab.trans hb)).2).comp (f := fun v : Stable m r => v.val j a i)
      (coord_continuous j a i).continuousAt
  exact h₁.mul h₂

theorem part_mul {v : Stable m r} (hv : Proper v.val) {i j c d a b : Fin m}
    (hi : i ≤ c) (hc : c ≤ a) (hab : a < b) (hb : b ≤ d) (hd : d ≤ j) :
    part v.val i j a b = part v.val i j c d * part v.val c d a b := by
  have hcd : c < d := hc.trans_lt (hab.trans_le hb)
  refine agree (f := fun v : Stable m r => part v.val i j a b)
    (g := fun v : Stable m r => part v.val i j c d * part v.val c d a b) proper_open
    (fun v hv => part_continuousAt hv (hi.trans hc) hab.le (hb.trans hd))
    (fun v hv => (part_continuousAt hv hi hcd.le hd).mul (part_continuousAt hv hc hab.le hb))
    (fun u _ => ?_) hv
  change part u.ratio i j a b = part u.ratio i j c d * part u.ratio c d a b
  rw [part_ratio u (hi.trans hc) hab (hb.trans hd),part_ratio u hi hcd hd,part_ratio u hc hab hb]
  have h₁ : u.w c d ≠ 0 := u.ne _ _ hcd.ne
  field_simp

theorem part_self {v : Stable m r} (hv : Proper v.val) {i j : Fin m} (h : i < j) :
    part v.val i j i j = 1 := by
  refine agree (f := fun v : Stable m r => part v.val i j i j) (g := fun _ => 1) proper_open
    (fun v hv => part_continuousAt hv le_rfl h.le le_rfl) (fun _ _ => continuousAt_const)
    (fun u _ => ?_) hv
  change part u.ratio i j i j = 1
  rw [part_ratio u le_rfl h le_rfl,div_self (u.ne _ _ h.ne)]

section Gaps
variable {n : ℕ}

theorem gaps_self (a : Fin (n+2)) : gaps a a = ∅ := by
  ext k
  simp only [mem_gaps,Finset.notMem_empty,iff_false]
  omega

/-- The power of the root of an interval is the sum over its gaps. -/
theorem Roots.sum_gaps [NeZero r] (u : Roots (n+2) r) {a b : Fin (n+2)} (h : a ≤ b) :
    ∑ k ∈ gaps a b, u.w k.castSucc k.succ ^ r = u.w a b ^ r := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from h)
  induction d generalizing b with
  | zero =>
    obtain rfl : a = b := Fin.ext (by omega)
    rw [gaps_self,sum_empty,u.diag,zero_pow (NeZero.ne r)]
  | succ d ih =>
    have hb := b.isLt
    let k : Fin (n+1) := ⟨a.val+d,by omega⟩
    have hk : k.succ = b := Fin.ext (by change a.val+d+1 = b.val; omega)
    have hak : a ≤ k.castSucc := Nat.le_add_right a.val d
    have hkb : k.castSucc ≤ b := by
      change a.val+d ≤ b.val
      omega
    have e : gaps a b = insert k (gaps a k.castSucc) := by
      ext l
      simp only [mem_insert,mem_gaps,Fin.val_castSucc,Fin.ext_iff]
      change _ ↔ l.val = a.val+d ∨ a.val ≤ l.val ∧ l.val < a.val+d
      omega
    have ni : k ∉ gaps a k.castSucc := by
      rw [mem_gaps,Fin.val_castSucc]
      omega
    rw [e,sum_insert ni,ih hak rfl,hk,add_comm]
    exact u.add a k.castSucc b hak hkb

variable [NeZero r]

/-- The part of a gap in an interval. -/
def share (v : Ratios (n+2)) (i j : Fin (n+2)) (k : Fin (n+1)) : ℂ := part v i j k.castSucc k.succ

theorem share_ratio (u : Roots (n+2) r) {i j : Fin (n+2)} {k : Fin (n+1)} (hk : k ∈ gaps i j) :
    share u.ratio i j k = u.w k.castSucc k.succ / u.w i j := by
  rw [mem_gaps] at hk
  exact part_ratio u (Fin.le_def.mpr hk.1) (Fin.castSucc_lt_succ) (Fin.le_def.mpr hk.2)

theorem share_continuousAt {v : Stable (n+2) r} (hv : Proper v.val) {i j : Fin (n+2)}
    {k : Fin (n+1)} (hk : k ∈ gaps i j) :
    ContinuousAt (fun v : Stable (n+2) r => share v.val i j k) v := by
  rw [mem_gaps] at hk
  exact part_continuousAt hv (Fin.le_def.mpr hk.1) (Fin.castSucc_lt_succ).le (Fin.le_def.mpr hk.2)

theorem share_mul {v : Stable (n+2) r} (hv : Proper v.val) {i j c d : Fin (n+2)}
    {k : Fin (n+1)} (hk : k ∈ gaps c d) (hi : i ≤ c) (hd : d ≤ j) :
    share v.val i j k = part v.val i j c d * share v.val c d k := by
  rw [mem_gaps] at hk
  exact part_mul hv hi (Fin.le_def.mpr hk.1) (Fin.castSucc_lt_succ) (Fin.le_def.mpr hk.2) hd

theorem sum_share {v : Stable (n+2) r} (hv : Proper v.val) {i j a b : Fin (n+2)}
    (hi : i ≤ a) (hab : a < b) (hb : b ≤ j) :
    ∑ k ∈ gaps a b, share v.val i j k ^ r = part v.val i j a b ^ r := by
  have sub : ∀ k ∈ gaps a b, k ∈ gaps i j := by
    intro k hk
    rw [mem_gaps] at hk ⊢
    have h₁ : i.val ≤ a.val := hi
    have h₂ : b.val ≤ j.val := hb
    omega
  refine agree (f := fun v : Stable (n+2) r => ∑ k ∈ gaps a b, share v.val i j k ^ r)
    (g := fun v : Stable (n+2) r => part v.val i j a b ^ r) proper_open
    (fun v hv => ?_) (fun v hv => (part_continuousAt hv hi hab.le hb).pow r) (fun u _ => ?_) hv
  · exact tendsto_finsetSum _ fun k hk => (share_continuousAt hv (sub k hk)).pow r
  · change ∑ k ∈ gaps a b, share u.ratio i j k ^ r = part u.ratio i j a b ^ r
    rw [part_ratio u hi hab hb,div_pow,← u.sum_gaps hab.le,sum_div]
    exact sum_congr rfl fun k hk => by rw [share_ratio u (sub k hk),div_pow]

theorem exists_share {v : Stable (n+2) r} (hv : Proper v.val) {i j : Fin (n+2)} (h : i < j) :
    ∃ k ∈ gaps i j, share v.val i j k ≠ 0 := by
  by_contra hc
  push Not at hc
  have s := sum_share hv le_rfl h le_rfl
  rw [part_self hv h,one_pow,sum_eq_zero fun k hk => by rw [hc k hk,zero_pow (NeZero.ne r)]] at s
  exact zero_ne_one s

open Classical in
/-- The length of the largest interval in which a gap is visible. -/
def reach (v : Ratios (n+2)) (k : Fin (n+1)) : ℕ :=
  (univ.filter fun x : Fin (n+2) × Fin (n+2) =>
    k ∈ gaps x.1 x.2 ∧ share v x.1 x.2 k ≠ 0).sup fun x => x.2.val - x.1.val

theorem le_reach {v : Ratios (n+2)} {i j : Fin (n+2)} {k : Fin (n+1)} (hk : k ∈ gaps i j)
    (h : share v i j k ≠ 0) : j.val - i.val ≤ reach v k := by
  classical
  exact le_sup (f := fun x : Fin (n+2) × Fin (n+2) => x.2.val - x.1.val)
    (mem_filter.mpr ⟨mem_univ (i,j),hk,h⟩)

theorem exists_reach {v : Stable (n+2) r} (hv : Proper v.val) (k : Fin (n+1)) :
    ∃ i j, k ∈ gaps i j ∧ share v.val i j k ≠ 0 ∧ j.val - i.val = reach v.val k := by
  classical
  have ne : (univ.filter fun x : Fin (n+2) × Fin (n+2) =>
      k ∈ gaps x.1 x.2 ∧ share v.val x.1 x.2 k ≠ 0).Nonempty := by
    refine ⟨(k.castSucc,k.succ),mem_filter.mpr ⟨mem_univ _,mem_gaps.mpr ⟨le_rfl,Nat.lt_succ_self _⟩,?_⟩⟩
    change part v.val k.castSucc k.succ k.castSucc k.succ ≠ 0
    rw [part_self hv Fin.castSucc_lt_succ]
    exact one_ne_zero
  obtain ⟨x,hx,e⟩ := exists_mem_eq_sup _ ne fun x : Fin (n+2) × Fin (n+2) => x.2.val - x.1.val
  rw [mem_filter] at hx
  exact ⟨x.1,x.2,hx.2.1,hx.2.2,e.symm⟩

/-- The order of the gaps at a stable sphere. -/
def order (v : Ratios (n+2)) (k : Fin (n+1)) : ℕ := reach v k * (n+2) + k.val

theorem order_injective (v : Ratios (n+2)) : Function.Injective (order v) := by
  intro k l h
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  have e := congrArg (· % (n+2)) h
  simp only [order] at e
  rwa [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e

theorem reach_le {v : Ratios (n+2)} {k l : Fin (n+1)} (h : order v k ≤ order v l) :
    reach v k ≤ reach v l := by
  by_contra hc
  rw [not_le] at hc
  have hl := l.isLt
  have := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt hc)
  simp only [order] at h
  rw [Nat.succ_mul] at this
  omega

/-- The largest gap of every interval is visible in it. -/
theorem share_top {v : Stable (n+2) r} (hv : Proper v.val) {i j : Fin (n+2)} (h : i < j) :
    share v.val i j (top (order v.val) i j) ≠ 0 := by
  set d := top (order v.val) i j with hd
  have dm : d ∈ gaps i j := top_mem _ h
  have large : ∀ k ∈ gaps i j, reach v.val k ≤ reach v.val d := fun k hk =>
    reach_le (le_top _ h hk)
  obtain ⟨a,b,dab,hs,e⟩ := exists_reach hv d
  have dm' := mem_gaps.mp dm
  have dab' := mem_gaps.mp dab
  by_cases c : a ≤ i ∧ j ≤ b
  · rw [share_mul hv dm c.1 c.2] at hs
    exact right_ne_zero_of_mul hs
  exfalso
  let l := min a i
  let u := max b j
  have la : l ≤ a := min_le_left _ _
  have li : l ≤ i := min_le_right _ _
  have bu : b ≤ u := le_max_left _ _
  have ju : j ≤ u := le_max_right _ _
  have lv : l.val = min a.val i.val := by
    rcases le_total a i with q | q
    · simp only [l,min_eq_left q]; exact (min_eq_left (Fin.le_def.mp q)).symm
    · simp only [l,min_eq_right q]; exact (min_eq_right (Fin.le_def.mp q)).symm
  have uv : u.val = max b.val j.val := by
    rcases le_total b j with q | q
    · simp only [u,max_eq_right q]; exact (max_eq_right (Fin.le_def.mp q)).symm
    · simp only [u,max_eq_left q]; exact (max_eq_left (Fin.le_def.mp q)).symm
  have long : b.val - a.val < u.val - l.val := by
    rw [Fin.le_def,Fin.le_def] at c
    omega
  have dlu : d ∈ gaps l u := mem_gaps.mpr (by omega)
  have z : share v.val l u d = 0 := by
    by_contra q
    have := le_reach dlu q
    omega
  have ab : a < b := Fin.lt_def.mpr (by omega)
  have z' : part v.val l u a b = 0 := by
    rw [share_mul hv dab la bu] at z
    exact (mul_eq_zero.mp z).resolve_right hs
  have s := sum_share hv (i := l) (j := u) le_rfl
    (show l < u from la.trans_lt (ab.trans_le bu)) le_rfl
  have s' := sum_share hv la ab bu
  rw [part_self hv (la.trans_lt (ab.trans_le bu)),one_pow] at s
  rw [z',zero_pow (NeZero.ne r)] at s'
  have sub : gaps a b ⊆ gaps l u := by
    intro k hk
    rw [mem_gaps] at hk ⊢
    omega
  rw [← sum_sdiff sub,s',add_zero] at s
  obtain ⟨k,hk,nz⟩ : ∃ k ∈ gaps l u \ gaps a b, share v.val l u k ≠ 0 := by
    by_contra q
    push Not at q
    rw [sum_eq_zero fun k hk => by rw [q k hk,zero_pow (NeZero.ne r)]] at s
    exact zero_ne_one s
  rw [mem_sdiff,mem_gaps,mem_gaps] at hk
  have k₁ := le_reach (mem_gaps.mpr hk.1) nz
  have k₂ := large k (mem_gaps.mpr (by omega))
  omega

end Gaps

end LeanK6.PeriodMaps.Spheres
end
