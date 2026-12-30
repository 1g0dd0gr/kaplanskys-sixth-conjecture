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

public import LeanK6.LinkInvariants.ProjectionChange.Expand

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable [Finite C] {L : SphereLink C} (F : SphereFraming L) {S T : Stereo} {q : E3}

def InChart (S : Stereo) (h : L.Avoids S) (col : C → D) (d : FramedLink D) :=
  Calculates (L.project S h).curve (F.project S h).vector col d

theorem expand_start (p : S.back q ≠ T.pole) (s : S.Positive) (t : T.Positive)
    (u : L.Avoids S) (col : C → D) (d : FramedLink D) :
    Calculates (imageCore (L.project S u) (expand S T q) 0)
      (imageVector (F.project S u) (fun r x => tangent S T (focus q r x)) 0) col d ↔
      InChart F S u col d := by
  have b := affine_iff (F.project S u) (-(tangent S T q q)) (positive_change s t p) col d
  unfold imageCore imageVector expand Function.comp
  simp only [zoom_zero,focus_zero,map_add,map_neg,sub_eq_add_neg]
  exact b

theorem expand_finish (q : E3) (u : L.Avoids S) (v : L.Avoids T)
    (col : C → D) (d : FramedLink D) :
    Calculates (imageCore (L.project S u) (expand S T q) 1)
      (imageVector (F.project S u) (fun r x => tangent S T (focus q r x)) 1) col d ↔
      InChart F T v col d := by
  have b := affine_iff (F.project T v) (-(change S T q)) (B:=ContinuousLinearMap.id ℝ E3)
    (by change 0 < LinearMap.det (LinearMap.id (R:=ℝ) (M:=E3)); simp) col d
  have z (c : C) (t : ℝ) : tangent S T ((L.project S u).curve c t)
      ((F.project S u).vector c t) = (F.project T v).vector c t := by
    rw [tangent,ContinuousLinearMap.comp_apply,F.pull_project,L.back_project]
    rfl
  have y (c : C) (t : ℝ) : change S T ((L.project S u).curve c t) = (L.project T v).curve c t := by
    rw [change,comp_apply,L.back_project]
    rfl
  unfold imageCore imageVector expand Function.comp
  simp only [zoom_one,focus_one,y,z,sub_eq_add_neg]
  exact b

theorem same_chart (s : S.Positive) (t : T.Positive) (u : L.Avoids S) (v : L.Avoids T)
    (col : C → D) (d : FramedLink D) : InChart F S u col d ↔ InChart F T v col d := by
  obtain ⟨q,p,g⟩ := common_focus u v
  have a := expand_family (F.project S u) p g
  exact (expand_start F p s t u col d).symm.trans
    ((a.equivalent 0 1 col d).trans (expand_finish F q u v col d))

def Computes (col : C → D) (d : FramedLink D) : Prop :=
  ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧ InChart F S h col d

variable {F} {col : C → D} {d e : FramedLink D}

theorem computes_iff (s : S.Positive) (u : L.Avoids S) :
    Computes F col d ↔ InChart F S u col d := by
  constructor
  · rintro ⟨T,v,t,q⟩
    exact (same_chart F t s v u col d).mp q
  exact fun q => ⟨S,u,s,q⟩

theorem Computes.unique (p : Computes F col d) (q : Computes F col e) : d = e := by
  obtain ⟨S,u,s,h⟩ := p
  exact Calculates.unique h ((computes_iff s u).mp q)

theorem computes (F : SphereFraming L) (col : C → D) : ∃ d, Computes F col d := by
  obtain ⟨S,s,u⟩ := L.exists_positive_chart
  obtain ⟨d,h⟩ := (of_smooth (F.project S u)).calculates col
  exact ⟨d,S,u,s,h⟩

end LeanK6.Divisibility.StereoChange
end

