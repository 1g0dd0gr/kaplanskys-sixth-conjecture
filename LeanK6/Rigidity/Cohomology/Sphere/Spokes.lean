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

public import LeanK6.Rigidity.Cohomology.Sphere.Rings
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)



def matchAt (k:T.Knob) (i:J) : Prop:=T.knobAt i k.1=k

def twistOne (k:T.Knob) (s:Circle) : T.Dials:=fun l=>if l=k then s else 1

theorem phase_single (k:T.Knob) (s:Circle) (i:J) (d:ℕ) :
    T.phase (T.twistOne k s) i d =
      if k.1.val<d ∧ T.matchAt k i then s else 1:=by
  unfold phase
  rw [Finset.prod_eq_single k.1]
  · unfold twistOne matchAt
    by_cases h:k.1.val<d
    · simp [h]
    simp [h]
  · intro b _ h
    have p:T.knobAt i b≠k:=fun e=>h (congrArg Prod.fst e)
    simp [twistOne,p]
  simp

theorem match_iff (k:T.Knob) {i:J} (h:T.matchAt k i) (j:J) :
    T.matchAt k j ↔ j ∈ T.branch (k.1.val+1) i:=by
  have b:T.branch (k.1.val+1) i=k.2:=congrArg Prod.snd h
  constructor
  · intro v
    have e:T.branch (k.1.val+1) j=k.2:=congrArg Prod.snd v
    rw [b,←e]
    exact T.own _ _
  intro p
  unfold matchAt
  refine Prod.ext rfl ?_
  exact (T.branch_eq (T.branch_mem.mp p) le_rfl).symm.trans b

theorem quiet (k:T.Knob) (s:Circle) (r:ℝ) (i:J) (h:¬T.matchAt k i):
    T.crown r (T.twistOne k s) i=T.crown r 1 i:=by
  unfold crown leaf
  simp only [phase_single,h,and_false,ite_false,phase_one]

theorem spin (k:T.Knob) (s:Circle) (r:ℝ) (i:J) (h:T.matchAt k i):
    T.crown r (T.twistOne k s) i=T.leaf r 1 i (k.1.val+1)+
      (s:ℂ)*(T.crown r 1 i-T.leaf r 1 i (k.1.val+1)):=by
  have h₀:T.leaf r (T.twistOne k s) i (k.1.val+1)=T.leaf r 1 i (k.1.val+1):=by
    apply Finset.sum_congr rfl
    intro d hd
    have e:¬k.1.val<d:=not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
    simp only [phase_single,e,false_and,ite_false,phase_one]
  let term:=fun u:T.Dials=>fun d=>T.coeff i d*(r:ℂ)^d*(T.phase u i d:ℂ)
  have eq (u:T.Dials):T.crown r u i=
      T.leaf r u i (k.1.val+1)+∑d∈Finset.Ico (k.1.val+1) (T.degree+1),term u d:=
    (Finset.sum_range_add_sum_Ico (term u) (Nat.succ_le_succ k.1.isLt.le)).symm
  rw [eq,eq 1,h₀,add_sub_cancel_left,Finset.mul_sum]
  apply congrArg (_+·)
  apply Finset.sum_congr rfl
  intro d hd
  have e:k.1.val<d:=(Finset.mem_Ico.mp hd).1
  simp only [term,phase_single,h,e,and_self,ite_true,phase_one,Circle.coe_one,mul_one]
  ring

section Orbit
variable {T} {r:ℝ} (a:T.Thin r) {m:ℕ} (e:Fin m≃J)

def Thin.orbit : C(T.Dials,Conf m):=
  ⟨fun u=>⟨T.crown r u ∘ e,(a.injective u).comp e.injective⟩,
    (continuous_pi fun i=>T.leaf_continuous r (e i) (T.degree+1)).subtype_mk _⟩

def Thin.selection (k:T.Knob):Finset (Fin m):=Finset.univ.filter (fun i=>T.matchAt k (e i))

def Thin.focus (k:T.Knob):ℂ:=
  if h:∃i,T.matchAt k i then T.leaf r 1 h.choose (k.1.val+1)
  else 0

theorem Thin.rotates (k:T.Knob) (s:Circle) (i:Fin m):
    ((a.orbit e) (T.twistOne k s)).val i =
      Rotate.coordinate (Thin.selection e k) (Thin.focus (r:=r) k) s ((a.orbit e) 1) i:=by
  change T.crown r (T.twistOne k s) (e i)=_
  rw [Rotate.coordinate]
  simp only [Thin.selection,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h:T.matchAt k (e i)
  · rw [ite_eq_left h,T.spin k s r _ h]
    have b:∃i,T.matchAt k i:=⟨_,h⟩
    have d:=T.leaf_eq (T.branch_mem.mp ((T.match_iff k b.choose_spec (e i)).mp h)) r 1
    rw [Thin.focus,dite_eq_left b,d]
    rfl
  rw [ite_eq_right h,T.quiet k s r _ h]
  rfl
end Orbit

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


open Rotate
open LeanK6.PeriodMaps.Atlas PathClasses
variable {T} {r:ℝ} (a:T.Thin r) {m:ℕ} (e:Fin m≃J)

def Thin.disk (k:T.Knob) (h:∃i,T.matchAt k i) :
    Cell (regions (Thin.selection e k) (Thin.focus (r:=r) k) (T.sizeAt r (k.1.val+1))):=by
  have lo:T.sizeAt r (k.1.val+1)/8<T.sizeAt r (k.1.val+1):=by linarith [a.radius_pos (k.1.val+1)]
  have hi:T.sizeAt r (k.1.val+1)<12*T.sizeAt r (k.1.val+1):=by linarith [a.radius_pos (k.1.val+1)]
  apply cellOfBounds _ _ _ (a.orbit e 1)
  · intro j hj
    have l:T.matchAt k (e j):=(Finset.mem_filter.mp hj).2
    rw [Thin.focus,dite_eq_left h]
    have t:=a.inside 1 (Nat.succ_le_succ k.1.isLt.le) ((T.match_iff k h.choose_spec _).mp l)
    rw [dist_eq_norm] at t
    exact t.trans lo
  intro j hj
  have l:e j∉T.branch (k.1.val+1) h.choose:=fun q=>hj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(T.match_iff k h.choose_spec _).mpr q⟩)
  rw [Thin.focus,dite_eq_left h]
  have t:=a.outside 1 (Nat.succ_le_succ k.1.isLt.le) l
  rw [dist_eq_norm] at t
  exact lt_trans hi t

def driving {A:Type} : Path (1:A→Circle) 1:=
  Path.pi (as:=1) (bs:=1) (fun _=>positiveCircle)

def spoke {A:Type} [DecidableEq A] (i:A) : Path (1:A→Circle) 1:=
  Path.pi (as:=1) (bs:=1) (fun j=>if j=i then positiveCircle else Path.refl 1)

theorem spoke_val (k:T.Knob) (t:I):spoke k t=T.twistOne k (positiveCircle t):=by
  funext j
  change (if j=k then positiveCircle else Path.refl 1) t=_
  by_cases h:j=k<;>simp [h,twistOne]

theorem Thin.occupied (k:T.Knob) (h:∃i,T.matchAt k i):
    (spoke k).map (a.orbit e).continuous =
      rigid (Thin.selection e k) (Thin.focus (r:=r) k) (a.disk e k h):=by
  apply Path.ext
  funext t
  apply Subtype.ext
  funext i
  change ((a.orbit e) (spoke k t)).val i=_
  rw [spoke_val,a.rotates]
  rfl

theorem Thin.idle (k:T.Knob) (h:¬∃i,T.matchAt k i):
    (spoke k).map (a.orbit e).continuous = Path.refl _:=by
  apply Path.ext
  funext t
  apply Subtype.ext
  funext i
  change ((a.orbit e) (spoke k t)).val i=_
  rw [spoke_val]
  exact T.quiet _ _ _ _ (fun b=>h ⟨_,b⟩)

theorem Thin.all (t:I) (i:Fin m):
    (a.orbit e (driving t)).val i =
      jet (T.degree+1) (T.coeff (e i)) ((r:ℂ) * (positiveCircle t:ℂ)):=
  T.diagonal r _ _

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
