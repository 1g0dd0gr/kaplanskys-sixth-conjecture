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

public import LeanK6.Moduli.Stacks.DisjointUnions.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

open Orbifold Orbifold.Coproduct

namespace Projection

variable {ι κ : Type} (A : ι → Orbifold.Atlas) (B : κ → Orbifold.Atlas) (k : ι → κ)
  (T : ∀ i, (A i).Orb ⥤ (B (k i)).Orb)

abbrev joinPieces : (atlas A).Orb ⥤ (atlas B).Orb :=
  combine A (fun i => T i ⋙ embed B (k i))

theorem joinPieces_map {i : ι} {x y : (A i).Orb} (f : x ⟶ y) :
    (joinPieces A B k T).map ((embed A i).map f) =
      (embed B (k i)).map ((T i).map f) :=
  congrArg (CategoryTheory.Sigma.desc (fun i => T i ⋙ embed B (k i))).map
    (split_embed A f)

theorem joined_equivalence (hk : Function.Bijective k)
    (h : ∀ i, (T i).IsEquivalence) : (joinPieces A B k T).IsEquivalence where
  full := ⟨by
    intro x y u
    obtain ⟨i,x,rfl⟩ := all_objects A x
    obtain ⟨j,y,rfl⟩ := all_objects A y
    have e : k i = k j := same_index B (x:=(T i).obj x) (y:=(T j).obj y) u
    obtain rfl : i = j := hk.1 e
    let q : (T i).obj x ⟶ (T i).obj y := (embed B (k i)).preimage u
    refine ⟨(embed A i).map ((T i).preimage q),?_⟩
    rw [joinPieces_map,(T i).map_preimage]
    exact (embed B (k i)).map_preimage u⟩
  faithful := ⟨by
    intro x y p q e
    obtain ⟨i,x,rfl⟩ := all_objects A x
    obtain ⟨j,y,rfl⟩ := all_objects A y
    obtain rfl : i = j := same_index A p
    obtain ⟨p,rfl⟩ := (embed A i).map_surjective p
    obtain ⟨q,rfl⟩ := (embed A i).map_surjective q
    rw [joinPieces_map,joinPieces_map] at e
    exact congrArg (embed A i).map ((T i).map_injective ((embed B (k i)).map_injective e))⟩
  essSurj := ⟨by
    intro y
    obtain ⟨j,y,rfl⟩ := all_objects B y
    obtain ⟨i,rfl⟩ := hk.2 j
    exact ⟨(embed A i).obj ((T i).objPreimage y),
      ⟨(embed B (k i)).mapIso ((T i).objObjPreimageIso y)⟩⟩⟩

end Projection

end LeanK6.Divisibility.Algebraic.Fibered
end
