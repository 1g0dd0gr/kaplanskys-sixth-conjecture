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

public import LeanK6.Moduli.Stacks.ChartMaps.Coding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}

open LeanK6.PeriodMaps.Atlas
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {P : X → B.Orb}

structure Steps (P : X → B.Orb) where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  step : ∀ {i x y : X}, x ∈ U i → y ∈ U i → (P x ⟶ P y)
  seq : ∀ {i x y z : X} (h : x ∈ U i) (k : y ∈ U i) (l : z ∈ U i),
    step h k ≫ step k l = step h l
  overlap : ∀ {i j x y : X} (h : x ∈ U i) (k : y ∈ U i) (l : x ∈ U j) (m : y ∈ U j),
    JoinedIn (U i ∩ U j) x y → step h k = step l m

namespace Steps
variable (S : Steps P) {i j x y z : X}

def gauge (i x : X) := if h : x ∈ S.U i then code (S.step (S.mem i) h) else 1

omit [LocallyPathConnectedSpace X] in
theorem gauge_step (h : x ∈ S.U i) (k : y ∈ S.U i) :
    S.gauge i x * code (S.step h k) = S.gauge i y := by
  rw [gauge,gauge,dite_eq_left h,dite_eq_left k,← code_comp,S.seq]

def charts : Charts X (GroupOf B) X where
  U := S.U
  op := S.op
  cov x := ⟨x,S.mem x⟩
  g := S.gauge
  trans i j x h k := by
    filter_upwards [pathComponentIn_mem_nhds
      (((S.op i).inter (S.op j)).mem_nhds ⟨h,k⟩)] with t ht
    have p : JoinedIn (S.U i ∩ S.U j) x t := ht
    rw [← S.gauge_step h p.target_mem.1,← S.gauge_step k p.target_mem.2,
      S.overlap h p.target_mem.1 k p.target_mem.2 p]
    group

def walk : Path.Homotopic.Quotient x y → GroupOf B :=
  _root_.Quotient.lift (fun p : Path x y => S.charts.T p) (by
    rintro p q ⟨h⟩
    exact S.charts.hom h)

theorem walk_id (x : X) : S.walk (.refl x) = 1 := S.charts.read_refl x

theorem walk_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    S.walk (p.trans q) = S.walk p * S.walk q := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact S.charts.read_trans p q

theorem walk_local (p : Path x y) (h : range p ⊆ S.U i) :
    S.walk ⟦p⟧ = code (S.step (h ⟨0,p.source⟩) (h ⟨1,p.target⟩)) :=
  (S.charts.in_chart p i (fun t => h (mem_range_self t))).trans
    (inv_mul_eq_iff_eq_mul.mpr (S.gauge_step _ _).symm)

theorem walks (p : Path x y) : ∃ f : P x ⟶ P y, S.walk ⟦p⟧ = code f := by
  refine PathClasses.path_induction S.U S.op (fun x => ⟨x,S.mem x⟩)
    (fun {x y} q => ∃ f : P x ⟶ P y, S.walk ⟦q⟧ = code f)
    (fun q i h => ⟨_,S.walk_local q h⟩) ?_ ?_ p
  · rintro x y z p q ⟨f,h⟩ ⟨g,k⟩
    exact ⟨f ≫ g,(S.walk_trans ⟦p⟧ ⟦q⟧).trans (by rw [h,k,code_comp])⟩
  · rintro x y p q h ⟨f,k⟩
    exact ⟨f,(congrArg S.walk (_root_.Quotient.sound h)).symm.trans k⟩

theorem exists_walk (p : Path.Homotopic.Quotient x y) : ∃ f : P x ⟶ P y, S.walk p = code f := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact S.walks p

def move (p : Path.Homotopic.Quotient x y) := (S.exists_walk p).choose

theorem code_move (p : Path.Homotopic.Quotient x y) : code (S.move p) = S.walk p :=
  (S.exists_walk p).choose_spec.symm

theorem move_refl (x : X) : S.move (.refl x) = 𝟙 _ :=
  code_injective ((S.code_move _).trans ((S.walk_id x).trans (code_id _).symm))

theorem move_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    S.move (p.trans q) = S.move p ≫ S.move q := by
  apply code_injective
  rw [code_comp,S.code_move,S.code_move,S.code_move,S.walk_trans]

theorem move_local (p : Path x y) (h : range p ⊆ S.U i) :
    S.move ⟦p⟧ = S.step (h ⟨0,p.source⟩) (h ⟨1,p.target⟩) :=
  code_injective ((S.code_move _).trans (S.walk_local p h))

end Steps

end LeanK6.Divisibility.ChartMaps
end

