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

public import LeanK6.Moduli.Stacks.LocalCharts.Prism
public import LeanK6.Moduli.Stacks.Orbifolds.Loops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


variable {ι J : Type} {P : ι → Test A.Orb} {Q : J → Test B.Orb}

structure Decomposition (P : ι → Test A.Orb) : Prop where
  full : ∀ i, (P i).map.Full
  reach : ∀ x : A.Orb, ∃ i, ∃ u, ∃ a : x ⟶ (P i).map.obj u, Vertical a
  disjoint : ∀ {i j} {u v}, ((P i).map.obj u ⟶ (P j).map.obj v) → i = j
  basic : ∀ i, ∀ {u v} (p : u ⟶ v), Vertical ((P i).map.map p) → Point.finish p = u.lift

namespace Decomposition
variable (D : Decomposition P)
include D

theorem square {i} {u v : Point (P i).model} (p : x ⟶ y)
    (l : x ⟶ (P i).map.obj u) (r : y ⟶ (P i).map.obj v) :
    ∃ q : u ⟶ v, l ≫ (P i).map.map q = p ≫ r := by
  have := D.full i
  obtain ⟨q,h⟩ := (P i).map.map_surjective (inv l ≫ p ≫ r)
  exact ⟨q,by rw [h,IsIso.hom_inv_id_assoc]⟩

theorem spans : Spans P := by
  intro x y p
  obtain ⟨i,u,l,h⟩ := D.reach x
  obtain ⟨j,v,r,k⟩ := D.reach y
  obtain rfl := D.disjoint (inv l ≫ p ≫ r)
  obtain ⟨q,e⟩ := D.square p l r
  have gen {x y : A.Orb} {g : x ⟶ y} (s : Vertical g) : Generated P g := by
    obtain ⟨a,rfl⟩ := s
    exact .jump a
  have m := ((gen h).comp (Generated.image i q)).comp (gen (vertical_inv k))
  rw [e,Category.assoc,Groupoid.comp_inv,Category.comp_id] at m
  exact m

theorem semisimple (E : LocalSystem A.Orb) :
    E.Semisimple ↔ ∀ i, (E.pull (P i).map).Semisimple := by
  constructor
  · intro h i u
    have := D.full i
    exact (h _).onto (f := (P i).map.mapVertexGroup u) (fun g => (P i).map.map_surjective g)
  intro h x
  obtain ⟨i,u,l,_⟩ := D.reach x
  have := D.full i
  apply FiniteDescent.conjugate E (inv l)
  intro W a
  obtain ⟨U,c,t⟩ := h i u W (fun g => a ((P i).map.map g))
  refine ⟨U,c,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := (P i).map.map_surjective g
  exact t g

end Decomposition

end LeanK6.Divisibility.Uniformization
end

