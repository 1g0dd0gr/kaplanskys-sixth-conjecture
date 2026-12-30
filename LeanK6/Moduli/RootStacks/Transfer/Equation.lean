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
public import LeanK6.Moduli.Stacks.Uniformization.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootTransfer
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal


open CategoryTheory Orbifold Uniformization
open scoped CategoryTheory.Prod

universe u v w z

variable {B : Orbifold.Atlas} {X : Type u} [Groupoid.{v} X]
    {Y : Type w} [Groupoid.{z} Y]
    {f g h k : B.Orb ⥤ X} {N : Normal B} {E : LocalSystem X} {a : E.H}

structure Equation (N : Normal B) (E : LocalSystem X) (a : E.H) (p : f ⟶ g) : Prop where
  first : (E.pull f).Semisimple
  last : (E.pull g).Semisimple
  value : ∀ x v, N.omega (E.pull g) last (E.pullH g a) x v =
    E.parallel (p.app x) (N.omega (E.pull f) first (E.pullH f a) x v)

theorem change_point (N : Normal B) (E : LocalSystem X) (a : E.H) (e : f ⟶ g)
    (s : (E.pull f).Semisimple) (t : (E.pull g).Semisimple) (x : B.Orb) (v : N.E) :
    N.omega (E.pull g) t (E.pullH g a) x v =
      E.parallel (e.app x) (N.omega (E.pull f) s (E.pullH f a) x v) := by
  rw [← E.prism_class e a]
  exact DFunLike.congr_fun (congrFun (N.natural (E.forward e) s t (E.pullH f a)) x) v

theorem pull_ss (e : f ⟶ g) (s : (E.pull f).Semisimple) : (E.pull g).Semisimple :=
  fun x => (s x).transport (E.parallel (e.app x)) (fun p v => (E.forward e).natural p v)

namespace Equation

variable {p : f ⟶ g} (c : Equation N E a p)
include c

theorem square {q : h ⟶ k} (i : f ⟶ h) (j : g ⟶ k)
    (comm : ∀ x, p.app x ≫ j.app x = i.app x ≫ q.app x) : Equation N E a q := by
  refine ⟨pull_ss i c.first,pull_ss j c.last,fun x v => ?_⟩
  rw [change_point N E a j c.last,change_point N E a i c.first,c.value,
    ← E.parallel_comp,← E.parallel_comp,comm]

end Equation

theorem along_pull (L : LocalSystem Y) (u : X ⥤ Y) {x y : X} (g : x ⟶ y)
    (v : (L.pull u).fiber x) : (L.pull u).parallel g v = L.parallel (u.map g) v := by
  apply (L.parallel (u.map g)).symm.injective
  exact ((L.pull u).T_parallel g v).trans (L.T_parallel _ v).symm

theorem post {p : f ⟶ g} (u : X ⥤ Y) (L : LocalSystem Y) (b : L.H)
    (c : Equation N (L.pull u) (L.pullH u b) p) :
    Equation N L b (Functor.whiskerRight p u) := by
  obtain ⟨w,rfl⟩ := L.class_surjective b
  exact ⟨c.first,c.last,fun x v => (c.value x v).trans (along_pull L u (p.app x) _)⟩

end LeanK6.Divisibility.RootTransfer
end
