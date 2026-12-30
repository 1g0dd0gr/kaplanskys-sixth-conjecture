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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbePaths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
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
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {x y : Pair t s r}
local notation "Q" => project J r O


def loopMap (x : Pair t s r) : Twisted t r × Twisted s r →*
    (nodePoint J hs x ⟶ nodePoint J hs x) :=
  ((gerbe J ht hs r).mapVertexGroup (pairPoint x)).comp (atPair ht hs x.1 x.2)

theorem loop_via (x : Pair t s r) (g : Twisted t r × Twisted s r) :
    nodeLoops J ht hs hn x (loopMap J x g) = classify J ((Q).map (byMotion g x)) := by
  change nodePaths J ht hs hn x x ((gerbe J ht hs r).map (atPair ht hs x.1 x.2 g)) = _
  rw [loop_split,CategoryTheory.Functor.map_comp,step_map,
    node_paths_comp J ht hs hn x (movePair t s r g x) x,
    leg_trivial,one_mul,jump_class]

theorem group (x : Pair t s r) :
    (nodeLoops J ht hs hn x).toMonoidHom.comp (loopMap J x) = (rotations J r).clutch := by
  apply MonoidHom.ext
  intro g
  exact (loop_via J x g).trans ((classify_map J _).trans (congrArg _ (byMotion_charge g x)))

theorem trivial_at (u : input x ⟶ input y) :
    classify J ((Q).map u) = 1 ↔ charge u ∈ (rotations J r).relation.range := by
  by_cases e : x = y
  · subst y
    have w := projected_iff J (𝟙 (input x)) u
    rw [CategoryTheory.Functor.map_id,charge_id,inv_one,mul_one] at w
    refine Iff.trans ?_ w
    rw [← classify_id J x]
    exact ⟨fun h => classify_injective J x x h.symm,fun h => congrArg _ h.symm⟩
  constructor
  · intro h
    have w := classify_mem J ((Q).map u)
    rw [h,map_one] at w
    exact (e w.symm).elim
  · rintro ⟨z,h⟩
    have w := charge_mem u
    rw [← h,← action_charge J y z,charge_mem] at w
    exact (e w.symm).elim

theorem kernel (x : Pair t s r) :
    (loopMap J x).ker = (rotations J r).relation.range := by
  ext g
  rw [MonoidHom.mem_ker,← (nodeLoops J ht hs hn x).map_eq_one_iff,loop_via,trivial_at,
    byMotion_charge]

theorem finite (x : Pair t s r) : Finite (loopMap J x).ker := by
  rw [kernel J x]
  exact Finite.of_surjective _ (rotations J r).relation.rangeRestrict_surjective

theorem surjective (x : Pair t s r) : Function.Surjective (loopMap J x) := by
  intro v
  obtain ⟨g,h⟩ := (rotations J r).clutch_onto (nodeLoops J ht hs hn x v)
  exact ⟨g,(nodeLoops J ht hs hn x).injective ((DFunLike.congr_fun (group J x) g).trans h)⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
