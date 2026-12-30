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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationDirection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

theorem cancel (i : space Z ⟶ A) [IsOpenImmersion i.left] {f g : Y ⟶ Z}
    (h : send f ≫ i = send g ≫ i) : f = g :=
  send_injective_left ((cancel_mono i.left).mp
    (congrArg (fun a : space Y ⟶ A => a.left) h))

namespace Cell

variable (c e : Cell F G)

def common : Set (Cell F G) := {l | (∃ a : l.T ⟶ c.T, l.u = send a ≫ c.u) ∧
  ∃ a : l.T ⟶ e.T, l.u = send a ≫ e.u}

theorem common_cover (s : A.left) (l : s ∈ Set.range c.u.left) (r : s ∈ Set.range e.u.left) :
    ∃ w ∈ c.common e, s ∈ Set.range w.u.left := by
  let D : A.left.Opens := ⟨_,c.u.left.isOpenMap.isOpen_range.inter e.u.left.isOpenMap.isOpen_range⟩
  obtain ⟨R,i,o,k,m⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show s ∈ D from ⟨l,r⟩)
  let j := overSite (A:=A) i
  obtain ⟨a,ha⟩ := open_lift c.u j (fun _ h => (m h).1)
  obtain ⟨b,hb⟩ := open_lift e.u j (fun _ h => (m h).2)
  let w : Cell F G := ⟨_,j,o,_,_,_,ha.symm ▸ c.first.restrict a,ha.symm ▸ c.other.restrict a⟩
  exact ⟨w,⟨⟨a,ha⟩,⟨b,hb⟩⟩,k⟩

theorem common_lift (f : Y ⟶ c.T) (g : Y ⟶ e.T) (k : send f ≫ c.u = send g ≫ e.u) :
    lifting (c.common e) (send f ≫ c.u) ∈ etaleTopology Y := by
  apply lifting_cover
  intro t
  apply c.common_cover
  · exact ⟨(send f).left t,rfl⟩
  · rw [k]
    exact ⟨(send g).left t,rfl⟩

end Cell

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
