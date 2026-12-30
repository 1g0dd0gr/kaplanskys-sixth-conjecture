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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCJetHomotopy
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.6 lines 814–821. Prefixes of the separated finite jets give the
cluster tree. At every positive level each occupied prefix carries its own
phase, including when a cluster persists across several levels. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)


def same (k:ℕ) (i j:J):Prop:=∀d<k,T.coeff i d=T.coeff j d

def branch (k:ℕ) (i:J) : Finset J:=Finset.univ.filter (T.same k i)

@[simp] theorem branch_mem {k:ℕ} {i j:J} : j∈T.branch k i ↔ T.same k i j:=by
  simp [branch]

@[simp] theorem own (k:ℕ) (i:J) : i∈T.branch k i:=T.branch_mem.mpr (fun _ _=>rfl)

theorem branch_eq {k m:ℕ} {i j:J} (h:T.same k i j) (l:m≤k) :
    T.branch m i=T.branch m j:=by
  ext x
  rw [branch_mem,branch_mem]
  exact ⟨fun a d hd=>(h d (hd.trans_le l)).symm.trans (a d hd),
    fun a d hd=>(h d (hd.trans_le l)).trans (a d hd)⟩

theorem hierarchy {k m:ℕ} {i j:J} (h:k≤m) :
    Disjoint (T.branch k i) (T.branch m j) ∨ T.branch m j ⊆ T.branch k i:=by
  by_cases c:j∈T.branch k i
  · right
    rw [T.branch_eq (T.branch_mem.mp c) le_rfl]
    exact fun x hx=>T.branch_mem.mpr fun d hd=>T.branch_mem.mp hx d (hd.trans_le h)
  left
  rw [Finset.disjoint_left]
  intro x hx ex
  exact c (T.branch_mem.mpr fun d hd=>(T.branch_mem.mp hx d hd).trans
    (T.branch_mem.mp ex d (hd.trans_le h)).symm)

theorem singleton_leaf (i:J) : T.branch (T.degree+1) i={i}:=by
  ext j
  rw [Finset.mem_singleton]
  constructor
  · intro h
    by_contra b
    obtain ⟨n,d,e,_⟩:=T.first i j (Ne.symm b)
    exact e (T.branch_mem.mp h n (Nat.lt_succ_of_le d))
  rintro rfl
  exact T.own _ _

abbrev Knob := Fin T.degree × Finset J
abbrev Dials := T.Knob → Circle

def knobAt (i:J) (a:Fin T.degree): T.Knob:=(a,T.branch (a.val+1) i)

def phase (u:T.Dials) (i:J) (d:ℕ):Circle:=
  ∏a:Fin T.degree,if a.val<d then u (T.knobAt i a) else 1

@[simp] theorem phase_one (i:J) (d:ℕ) : T.phase 1 i d=1:=by simp [phase]

theorem phase_eq {k:ℕ} {i j:J} (h:T.same k i j) (u:T.Dials) (d:ℕ) (l:d≤k):
    T.phase u i d=T.phase u j d:=by
  apply Finset.prod_congr rfl
  intro a _
  split
  · rename_i b
    rw [knobAt,knobAt,T.branch_eq h (Nat.succ_le_of_lt (b.trans_le l))]
  rfl

theorem phase_const (s:Circle) (i:J) {d:ℕ} (l:d≤T.degree) :
    T.phase (fun _=>s) i d=s^d:=by
  rw [phase,← Finset.prod_filter,Finset.prod_const]
  suffices h:(Finset.univ.filter (fun a:Fin T.degree=>a.val<d)).card=d by rw [h]
  rw [←Fintype.card_subtype]
  let E:{a:Fin T.degree//a.val<d}≃Fin d:=
    ⟨fun a=>⟨_,a.2⟩,fun a=>⟨⟨a.val,a.isLt.trans_le l⟩,a.isLt⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Fintype.card_congr E,Fintype.card_fin]

def leaf (r:ℝ) (u:T.Dials) (i:J) (k:ℕ):ℂ:=
  ∑d ∈ Finset.range k,T.coeff i d * (r:ℂ)^d * (T.phase u i d:ℂ)

abbrev crown (r:ℝ) (u:T.Dials) (i:J):ℂ:=T.leaf r u i (T.degree+1)

theorem leaf_eq {k:ℕ} {i j:J} (h:T.same k i j) (r:ℝ) (u:T.Dials) :
    T.leaf r u i k=T.leaf r u j k:=by
  apply Finset.sum_congr rfl
  intro d hd
  have t:=Finset.mem_range.mp hd
  rw [h d t,T.phase_eq h u d t.le]

theorem diagonal (r:ℝ) (s:Circle) (i:J):
    T.crown r (fun _=>s) i=jet (T.degree+1) (T.coeff i) ((r:ℂ)*(s:ℂ)):=by
  apply Finset.sum_congr rfl
  intro d h
  rw [T.phase_const s i (Nat.le_of_lt_succ (Finset.mem_range.mp h))]
  have hv:((s^d:Circle):ℂ)=(s:ℂ)^d:=map_pow Circle.coeHom s d
  rw [hv,mul_pow,mul_assoc]

theorem leaf_continuous (r:ℝ) (i:J) (k:ℕ) :
    Continuous (fun u:T.Dials=>T.leaf r u i k):=by
  unfold leaf
  apply continuous_finsetSum
  intro d hd
  refine continuous_const.mul (continuous_subtypeVal.comp (show Continuous (fun u:T.Dials=>T.phase u i d) from ?_))
  unfold phase
  apply continuous_finsetProd
  intro a ha
  by_cases p:a.val<d
  · simp only [p,ite_true]
    exact continuous_apply _
  simp only [p,ite_false]
  exact continuous_const

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)


def mass (i:J):ℝ:=∑d∈Finset.range (T.degree+1),‖T.coeff i d‖
def scale:ℝ:=1+8*∑i,T.mass i

theorem mass_nonneg (i:J) :0≤T.mass i:=by unfold mass;positivity

theorem scale_pos:0<T.scale:=by
  unfold scale
  have p:=Finset.sum_nonneg (s:=Finset.univ) fun i _=>T.mass_nonneg i
  linarith

theorem mass_bound (i:J):T.mass i<T.scale/8:=by
  have e:=Finset.single_le_sum (f:=T.mass) (fun i _=>T.mass_nonneg i)
    (Finset.mem_univ i)
  unfold scale
  linarith

structure Thin (r:ℝ):Prop where
  pos:0<r
  small:r<1/4
  gap:∀i j k,k≤T.degree→T.coeff i k≠T.coeff j k→16*T.scale*r<‖T.coeff i k - T.coeff j k‖

theorem eventually_thin:∀ᶠr in 𝓝[>] (0:ℝ),T.Thin r:=by
  have h:∀ᶠr in 𝓝[>] (0:ℝ),∀i j:J,∀k:Fin (T.degree+1),
      T.coeff i k.val≠T.coeff j k.val→16*T.scale*r<‖T.coeff i k.val - T.coeff j k.val‖:=by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases z:T.coeff i k.val=T.coeff j k.val
    · exact Eventually.of_forall fun _ e=>False.elim (e z)
    have b:16*T.scale*0<‖T.coeff i k.val - T.coeff j k.val‖:=by
      rw [mul_zero];exact norm_sub_pos_iff.mpr z
    have l:Tendsto (fun r:ℝ=>16*T.scale*r) (𝓝[>] 0) (𝓝 (16*T.scale*0)):=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    exact (l.eventually (gt_mem_nhds b)).mono fun _ p _=>p
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ)<1/4 by norm_num)),h] with r hr sm k
  exact ⟨hr,sm,fun i j d dt=>k i j ⟨d,Nat.lt_succ_of_le dt⟩⟩

variable {T} {r:ℝ} (a:T.Thin r)

abbrev sizeAt (T:ExpansionData z) (r:ℝ) (k:ℕ):ℝ:=T.scale*r^k

include a
theorem Thin.shrink {k m:ℕ} (h:k≤m):T.sizeAt r m≤T.sizeAt r k:=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a.pos.le (by linarith [a.small]) h) T.scale_pos.le

theorem Thin.tail (u:T.Dials) (i:J) {k m:ℕ} (km:k≤m) (t:m≤T.degree+1):
    ‖T.leaf r u i m-T.leaf r u i k‖ < T.sizeAt r k / 8:=by
  let f:=fun d=>T.coeff i d*(r:ℂ)^d*(T.phase u i d:ℂ)
  change ‖(∑d∈Finset.range m,f d) - (∑d∈Finset.range k,f d)‖ < _
  rw [←Finset.sum_range_add_sum_Ico f km,add_sub_cancel_left]
  calc
    _ ≤ ∑d∈Finset.Ico k m,‖f d‖:=norm_sum_le _ _
    _ ≤ ∑d∈Finset.Ico k m,‖T.coeff i d‖*r^k:=by
      apply Finset.sum_le_sum
      intro d hd
      simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.pos,
        Circle.norm_coe,mul_one]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one a.pos.le (by linarith [a.small]) (Finset.mem_Ico.mp hd).1)
        (norm_nonneg _)
    _ ≤ (T.mass i)*r^k:=by
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg a.pos.le _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd=>Finset.mem_range.mpr ((Finset.mem_Ico.mp hd).2.trans_le t)) (fun _ _ _=>norm_nonneg _)
    _ < _:=by
      have e:=mul_lt_mul_of_pos_right (T.mass_bound i) (pow_pos a.pos k)
      unfold sizeAt
      linarith

theorem Thin.open_gap (i j:J) (k:ℕ) (t:k≤T.degree)
    (e:T.coeff i k≠T.coeff j k) (h:T.same k i j) (u:T.Dials):
    16*T.sizeAt r (k+1)<‖T.leaf r u i (k+1)-T.leaf r u j (k+1)‖:=by
  simp only [leaf,Finset.sum_range_succ]
  change _ < ‖(T.leaf r u i k+_) - (T.leaf r u j k+_)‖
  rw [T.leaf_eq h,add_sub_add_left_eq_sub,T.phase_eq h u _ le_rfl,←sub_mul,←sub_mul]
  simp only [norm_mul,Circle.norm_coe,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.pos,mul_one]
  have g:=mul_lt_mul_of_pos_right (a.gap i j k t e) (pow_pos a.pos k)
  unfold sizeAt
  rw [pow_succ]
  linarith

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)

variable {T} {r:ℝ} (a:T.Thin r)

private theorem far_arith {R S A B C D E:ℝ}
    (pos:0<R) (p:16*R<A) (b:B<R/8) (c:C<R/8) (h:S≤R) (q:A≤B+D) (f:D≤E+C):
    12*S<E:=by linarith

private theorem near_arith {R S A B C D:ℝ}
    (pos:0<R) (p:S<R/4) (b:B<R/8) (c:C≤D) (h:D≤S) (q:A≤C+B):A<R:=by linarith

include a
theorem Thin.radius_pos (k:ℕ) :0<T.sizeAt r k:=mul_pos T.scale_pos (pow_pos a.pos _)

theorem Thin.far (u:T.Dials) {i j:J} {k m:ℕ}
    (kt:k≤T.degree+1) (mt:m≤T.degree+1)
    (h:¬T.same (min k m) i j) :
    12 * max (T.sizeAt r k) (T.sizeAt r m) <
      dist (T.leaf r u i k) (T.leaf r u j m):=by
  have ne:i≠j:=by rintro rfl;exact h fun _ _=>rfl
  obtain ⟨d,b,nd,q⟩:=T.first i j ne
  have dp:d<min k m:=by by_contra! l;exact h fun v p=>q v (p.trans_le l)
  obtain ⟨dk,dm⟩:=lt_min_iff.mp dp
  have g:=a.open_gap i j d b nd q u
  have h₁:=a.tail u i (Nat.succ_le_of_lt dk) kt
  have h₂:=a.tail u j (Nat.succ_le_of_lt dm) mt
  have h₃:=max_le (a.shrink (Nat.succ_le_of_lt dk)) (a.shrink (Nat.succ_le_of_lt dm))
  rw [←dist_eq_norm] at h₁ h₂ g
  have e:=dist_triangle (T.leaf r u i (d+1)) (T.leaf r u i k) (T.leaf r u j (d+1))
  rw [dist_comm (T.leaf r u i (d+1)) (T.leaf r u i k)] at e
  have f:=dist_triangle (T.leaf r u i k) (T.leaf r u j m) (T.leaf r u j (d+1))
  exact far_arith (a.radius_pos (d+1)) g h₁ h₂ h₃ e f

theorem Thin.inside (u:T.Dials) {i j:J} {k:ℕ} (kt:k≤T.degree+1)
    (h:j∈T.branch k i):
    dist (T.crown r u j) (T.leaf r u i k)<T.sizeAt r k/8:=by
  rw [T.leaf_eq (T.branch_mem.mp h),dist_eq_norm]
  exact a.tail _ j kt le_rfl

theorem Thin.outside (u:T.Dials) {i j:J} {k:ℕ} (kt:k≤T.degree+1)
    (h:j∉T.branch k i):
    12*T.sizeAt r k < dist (T.crown r u j) (T.leaf r u i k):=by
  have l:¬T.same (min k (T.degree+1)) i j:=by
    rw [min_eq_left kt];exact fun e=>h (T.branch_mem.mpr e)
  have q:=a.far u kt le_rfl l
  rw [dist_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) q

theorem Thin.injective (u:T.Dials):Function.Injective (T.crown r u):=by
  intro i j e
  by_contra n
  have h:j∉T.branch (T.degree+1) i:=by rw [singleton_leaf,Finset.mem_singleton];exact Ne.symm n
  have b:=a.outside u le_rfl h
  change 12*T.sizeAt r (T.degree+1)<dist (T.crown r u j) (T.crown r u i) at b
  rw [e,dist_self] at b
  linarith [a.radius_pos (T.degree+1)]

theorem Thin.nested (u:T.Dials) {i j:J} {k m:ℕ} (lt:k<m) (t:m≤T.degree+1)
    (h:j∈T.branch k i):
    Metric.closedBall (T.leaf r u j m) (T.sizeAt r m) ⊆
      Metric.ball (T.leaf r u i k) (T.sizeAt r k):=by
  have l:T.sizeAt r (k+1)<T.sizeAt r k/4:=by
    have f:=mul_lt_mul_of_pos_left a.small (a.radius_pos k)
    unfold sizeAt at *
    rw [pow_succ];linarith
  have e:=a.tail u j lt.le t
  rw [←dist_eq_norm] at e
  intro x hx
  rw [mem_closedBall] at hx
  rw [mem_ball,T.leaf_eq (T.branch_mem.mp h)]
  have q:=dist_triangle x (T.leaf r u j m) (T.leaf r u j k)
  exact near_arith (a.radius_pos k) l e hx (a.shrink (Nat.succ_le_of_lt lt)) q

theorem Thin.separate (u:T.Dials) {i j:J} {k m:ℕ} (kt:k≤T.degree+1)
    (mt:m≤T.degree+1) (dis:Disjoint (T.branch k i) (T.branch m j)):
    Disjoint (Metric.closedBall (T.leaf r u i k) (T.sizeAt r k))
      (Metric.closedBall (T.leaf r u j m) (T.sizeAt r m)):=by
  have n:¬T.same (min k m) i j:=by
    intro s
    rcases le_total k m with l|l
    · rw [min_eq_left l] at s
      exact Finset.disjoint_left.mp dis (T.branch_mem.mpr s) (T.own _ _)
    rw [min_eq_right l] at s
    exact Finset.disjoint_left.mp dis (T.own k i)
      (T.branch_mem.mpr fun d hd=>(s d hd).symm)
  rw [Set.disjoint_left]
  intro x g h
  rw [mem_closedBall,dist_comm] at g
  rw [mem_closedBall] at h
  linarith [a.far u kt mt n,dist_triangle (T.leaf r u i k) x (T.leaf r u j m),
    le_max_left (T.sizeAt r k) (T.sizeAt r m),le_max_right (T.sizeAt r k) (T.sizeAt r m),
    a.radius_pos k]

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
