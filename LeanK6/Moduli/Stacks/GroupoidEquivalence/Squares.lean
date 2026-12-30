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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Labels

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

theorem chart_match {f g : Orbifold.Arrow A.Obj} (p : Path f g) {i j : A.Obj}
    (h : ∀ t, (p t).src ∈ P.left.U i) (k : ∀ t, (p t).tgt ∈ P.left.U j) :
    P.gauge i f.src * P.mark f.hom * (P.gauge j f.tgt)⁻¹ =
      P.gauge i g.src * P.mark g.hom * (P.gauge j g.tgt)⁻¹ := by
  have e := P.pivot_path (s:=fun t => (p t).src) (t:=fun t => (p t).tgt)
    (fun t => P.atChart (h t)) (fun t => P.atChart (k t)) (fun t => (p t).hom)
    ((P.left.cont i).comp_continuous (A.source.comp p.continuous) h)
    ((P.left.cont j).comp_continuous (A.target.comp p.continuous) k) p.continuous 0 1
  rwa [← P.mark_square,← P.mark_square,← P.gauge_eq,← P.gauge_eq,← P.gauge_eq,← P.gauge_eq,
    p.source,p.target] at e

theorem walk_square {f g : Orbifold.Arrow A.Obj} (p : Path f g) :
    P.walk ⟦p.map A.source⟧ * P.mark g.hom = P.mark f.hom * P.walk ⟦p.map A.target⟧ := by
  let U (d : A.Obj × A.Obj) := {w : Orbifold.Arrow A.Obj |
    w.src ∈ P.left.U d.1 ∧ w.tgt ∈ P.left.U d.2}
  have op (d : A.Obj × A.Obj) : IsOpen (U d) :=
    ((P.left.op _).preimage A.source).inter ((P.left.op _).preimage A.target)
  refine PathClasses.path_induction U op (fun w => ⟨(w.src,w.tgt), P.left.mem _,P.left.mem _⟩)
    (fun {f g} p => P.walk ⟦p.map A.source⟧ * P.mark g.hom =
      P.mark f.hom * P.walk ⟦p.map A.target⟧) ?_ ?_ ?_ p
  · rintro f g p ⟨i,j⟩ h
    have m := P.chart_match p (i:=i) (j:=j) (fun t => (h (mem_range_self t)).1)
      (fun t => (h (mem_range_self t)).2)
    rw [P.walk_near _ (i:=i) (by rintro _ ⟨t,rfl⟩;exact (h (mem_range_self t)).1),
        P.walk_near _ (i:=j) (by rintro _ ⟨t,rfl⟩;exact (h (mem_range_self t)).2)]
    rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc,← mul_assoc,m,inv_mul_cancel_right]
  · intro f g k p q h t
    rw [Path.map_trans,Path.map_trans]
    have e {a b c : A.Obj} (r : Path a b) (s : Path b c) :
        P.walk ⟦r.trans s⟧ = P.walk ⟦r⟧ * P.walk ⟦s⟧ := P.walk_trans ⟦r⟧ ⟦s⟧
    rw [e,e,mul_assoc,t,← mul_assoc,h,mul_assoc]
  · intro f g p q h k
    have e {s : Orbifold.Arrow A.Obj → A.Obj} (u : Continuous s) :
        P.walk ⟦p.map u⟧ = P.walk ⟦q.map u⟧ :=
      congrArg P.walk (_root_.Quotient.sound (h.map ⟨s,u⟩))
    rwa [← e A.source,← e A.target]

def reading : A.Descent (Point M) where
  obj a := ⟨P.over (P.fixed a).val⟩
  segment p := P.walk p
  jump g := P.mark g
  segment_refl := P.walk_id
  segment_trans := P.walk_trans
  jump_id := P.mark_id
  jump_comp := P.mark_comp
  square := P.walk_square

def labels := P.reading.functor

def label {d e : A.Orb} (f : d ⟶ e) : M.group := Point.label (P.labels.map f)

theorem label_segment (p : Path.Homotopic.Quotient a b) :
    P.label (A.segment p) = P.walk p := P.reading.map_segment p

theorem label_jump (g : a ⟶ b) : P.label (A.jump g) = P.mark g := P.reading.map_jump g

theorem label_comp {d e f : A.Orb} (u : d ⟶ e) (v : e ⟶ f) :
    P.label (u ≫ v) = P.label u * P.label v := P.labels.map_comp u v

def relative (x y : P.X) (f : A.vertex (P.base x) ⟶ A.vertex (P.base y)) : M.group :=
  P.adjust (P.self x) * P.label f * (P.adjust (P.self y))⁻¹

theorem relative_cross {g : M.group} (e : g • P.over y = P.over x) :
    P.relative x y (P.cross e) = g := by
  rw [relative,cross,P.label_jump,P.mark_square,P.pivot_self,P.tag_change]

theorem relative_path (p : Path x y) :
    P.relative x y (A.segment ⟦p.map P.base.continuous⟧) = 1 := by
  rw [relative,P.label_segment,P.walk_on]
  group

theorem relative_comp (f : A.vertex (P.base x) ⟶ A.vertex (P.base y))
    (g : A.vertex (P.base y) ⟶ A.vertex (P.base z)) :
    P.relative x z (f ≫ g) = P.relative x y f * P.relative y z g := by
  rw [relative,relative,relative,P.label_comp]
  group

end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

