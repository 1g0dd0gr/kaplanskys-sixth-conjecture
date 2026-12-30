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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeLoops
public import LeanK6.Moduli.Relabeling.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [NeZero r]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Orbifold Moduli Moduli.Grafted Moduli.Partitions
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.PeriodMaps.Canonical

namespace Partitions

variable {n : ℕ} (e : m+1 = n) (d : Partition n)

theorem loop_map (hm : 2 ≤ m) (x : Sources e d r) :
    (loops e d hm x).toMonoidHom.comp (clutchMap e d x) = (faceNode r e d).clutch := by
  let : Fact (2 ≤ big e d) := ⟨big_two e d⟩
  let : Fact (2 ≤ small e d) := ⟨small_two e d⟩
  let : Fact (2 ≤ m) := ⟨hm⟩
  let J := boundaryJoin e d
  apply MonoidHom.ext
  intro u
  change nodeLoops J (big_two e d) (small_two e d) hm x
    ((reindexLoops e d x).symm (reindexLoops e d x (loopMap J x u))) = _
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (Gerbe.group J x) u

section Fiber

local instance high : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance low : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d

theorem loop_fiber (hm : 2 ≤ m) (x : Sources e d r) (a : point e d x ⟶ point e d x) :
    let y := jointAction J (big_two e d) (small_two e d) r (loops e d hm x a) x
    ∃ p : input y ⟶ input x, clutchMap e d x (charge p) = a ∧
      ∀ q : input y ⟶ input x, clutchMap e d x (charge q) = a ↔
        ∃! z, action J (input y).1 (input y).2 z ≫ p = q := by
  let : Fact (2 ≤ m) := ⟨hm⟩
  intro y
  obtain ⟨p,hp,h⟩ := (LabelAction.partition_gerbe e d r).fiber y x ⟨loops e d hm x a,rfl⟩
  have lift (u : input y ⟶ input x) :
      clutchMap e d x (charge u) = a ↔
        (faceNode r e d).clutch (charge u) = loops e d hm x a := by
    rw [← (loops e d hm x).injective.eq_iff]
    exact iff_of_eq (congrArg (· = loops e d hm x a)
      (LabelAction.loop_read e d u))
  exact ⟨p,(lift p).mpr hp,fun q => (lift q).trans (h q)⟩

theorem clutch_onto (hm : 2 ≤ m) (x : Sources e d r) : Function.Surjective (clutchMap e d x) := by
  intro a
  obtain ⟨p,hp,_⟩ := loop_fiber e d hm x a
  exact ⟨charge p,hp⟩

end Fiber

theorem kernel (hm : 2 ≤ m) (x : Sources e d r) :
    (clutchMap e d x).ker = (faceNode r e d).relation.range := by
  let : Fact (2 ≤ big e d) := ⟨big_two e d⟩
  let : Fact (2 ≤ small e d) := ⟨small_two e d⟩
  let : Fact (2 ≤ m) := ⟨hm⟩
  refine Eq.trans ?_ (Gerbe.kernel (boundaryJoin e d) x)
  apply Subgroup.ext
  intro u
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  change reindexLoops e d x (loopMap (boundaryJoin e d) x u) = 1 ↔
    loopMap (boundaryJoin e d) x u = 1
  exact (reindexLoops e d x).map_eq_one_iff

end Partitions
end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
