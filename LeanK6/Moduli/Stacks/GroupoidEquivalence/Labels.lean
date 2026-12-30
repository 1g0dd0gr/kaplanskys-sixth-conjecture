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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Point

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

def gauge (i a : A.Obj) : M.group := if h : a ∈ P.left.U i then P.adjust (P.atChart h) else 1

theorem gauge_eq {i : A.Obj} (h : a ∈ P.left.U i) : P.gauge i a = P.adjust (P.atChart h) :=
  dite_eq_left h

theorem gauge_transition (i j a : A.Obj) (h : a ∈ P.left.U i) (k : a ∈ P.left.U j) :
    ∀ᶠ b in 𝓝 a, P.gauge i b * (P.gauge j b)⁻¹ = P.gauge i a * (P.gauge j a)⁻¹ := by
  let V := P.left.U i ∩ P.left.U j
  let v : V := ⟨a,h,k⟩
  have u := P.pivot_continuous (s:=fun w : V => w.val) (t:=fun w : V => w.val)
    (fun w => P.atChart w.property.1) (fun w => P.atChart w.property.2) (fun w => 𝟙 w.val)
    (continuousOn_iff_continuous_domRestrict.mp ((P.left.cont i).mono inter_subset_left))
    (continuousOn_iff_continuous_domRestrict.mp ((P.left.cont j).mono inter_subset_right))
    (A.unit.comp continuous_subtypeVal)
  have o : IsOpen V := (P.left.op i).inter (P.left.op j)
  have t := u.eventually_eq v
  have r : ∀ᶠ w in 𝓝 v, P.gauge i w.val * (P.gauge j w.val)⁻¹ =
      P.gauge i a * (P.gauge j a)⁻¹ := by
    filter_upwards [t] with w q
    rw [P.gauge_eq w.property.1,P.gauge_eq w.property.2,P.gauge_eq h,P.gauge_eq k,
      P.adjust_pair,P.adjust_pair]
    exact q
  rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq v]
  exact r

def charts : Charts A.Obj M.group A.Obj where
  U := P.left.U
  op := P.left.op
  cov x := ⟨x,P.left.mem x⟩
  g := P.gauge
  trans := P.gauge_transition

def walk : Path.Homotopic.Quotient a b → M.group :=
  _root_.Quotient.lift (fun p : Path a b => P.charts.T p) (by
    rintro p q ⟨h⟩
    exact P.charts.hom h)

theorem walk_id (a : A.Obj) : P.walk (.refl a) = 1 := P.charts.read_refl a

theorem walk_trans (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    P.walk (p.trans q) = P.walk p * P.walk q := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact P.charts.read_trans p q

theorem walk_near (p : Path a b) {i : A.Obj} (h : Set.range p ⊆ P.left.U i) :
    P.walk ⟦p⟧ = (P.gauge i a)⁻¹ * P.gauge i b :=
  P.charts.in_chart p i (fun t => h (mem_range_self t))

theorem path_endpoints {Y : Type} [TopologicalSpace Y] {d e : Y} (p : Path d e) {U : Set Y}
    (h : Set.range p ⊆ U) : d ∈ U ∧ e ∈ U :=
  ⟨h ⟨0,p.source⟩,h ⟨1,p.target⟩⟩

theorem walk_compare {Y : Type} [TopologicalSpace Y] {d e : Y} (p : Path d e)
    (s : C(Y,A.Obj)) (u : ∀ z, P.Fiber (s z)) (hu : Continuous fun z => (u z).val) :
    P.walk ⟦p.map s.continuous⟧ = (P.adjust (u d))⁻¹ * P.adjust (u e) := by
  refine PathClasses.path_induction (fun i => s ⁻¹' P.left.U i)
    (fun i => (P.left.op i).preimage s.continuous) (fun z => ⟨_,P.left.mem (s z)⟩)
    (fun {d e} q => P.walk ⟦q.map s.continuous⟧ = (P.adjust (u d))⁻¹ * P.adjust (u e))
    ?_ ?_ ?_ p
  · intro d e q i h
    have h' (t) : s (q t) ∈ P.left.U i := h (mem_range_self _)
    have hs := s.continuous.comp q.continuous
    have c := P.pivot_path (s:=fun t => s (q t)) (t:=fun t => s (q t))
      (fun t => P.atChart (h' t)) (fun t => u (q t)) (fun t => 𝟙 _)
      ((P.left.cont i).comp_continuous hs h') (hu.comp q.continuous) (A.unit.comp hs) 0 1
    rw [← P.adjust_pair,← P.adjust_pair,← P.gauge_eq,← P.gauge_eq,q.source,q.target] at c
    rw [P.walk_near _ (i:=i) (by rintro _ ⟨t,rfl⟩;exact h' t)]
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,c]
    group
  · intro d e f p q h k
    rw [Path.map_trans]
    refine (P.walk_trans ⟦p.map s.continuous⟧ ⟦q.map s.continuous⟧).trans ?_
    rw [h,k]
    group
  · intro d e p q h k
    exact (congrArg P.walk (_root_.Quotient.sound (h.map s))).symm.trans k

theorem walk_on (p : Path x y) :
    P.walk ⟦p.map P.base.continuous⟧ = (P.adjust (P.self x))⁻¹ * P.adjust (P.self y) :=
  P.walk_compare p P.base P.self continuous_id

end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

