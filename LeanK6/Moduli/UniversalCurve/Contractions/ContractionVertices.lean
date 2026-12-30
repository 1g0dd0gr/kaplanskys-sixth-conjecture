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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionRatios

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Finset
variable {m : ℕ} {K : Type} [Field K]
variable {T : Tree m} {i j k a b : Fin m} {S U : Cluster m}

namespace Positions

variable (x : Positions T K)

open Data.Field Components

theorem domain (h : i ≠ j) : Data.Field.domain x.data i j = T.join i j := by
  ext k
  simp only [Data.Field.domain,mem_filter,mem_univ,true_and,data,isUnit_iff_ne_zero]
  exact ⟨fun e => by_contra fun n => e (x.absent h n),fun e => x.finite h e⟩

theorem join (h : i ≠ j) : (reconstruct x.data).join i j = T.join i j :=
  (Components.domain_eq x.data h).symm.trans (x.domain h)

theorem vertices : T.vertices = (reconstruct x.data).vertices := by
  ext S
  change S ∈ T.vertices ↔ S ∈ univ.filter (Data.Field.occurs x.data)
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro e
    obtain ⟨i,j,f⟩ := T.at_vertex e
    exact ⟨i,j,f.ne,(x.domain f.ne).trans f.join_eq⟩
  rintro ⟨i,j,h,rfl⟩
  rw [x.domain h]
  exact (T.fork h).vertex

def vertex : T.Vertex ≃ Components.Vtx x.data where
  toFun V := ⟨V.val,by rw [← x.vertices]; exact V.property⟩
  invFun V := ⟨V.val,by rw [x.vertices]; exact V.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def edge : T.Node ≃ Components.Edge x.data where
  toFun N := ⟨x.vertex N.val,N.property⟩
  invFun N := ⟨x.vertex.symm N.val,N.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem upper (N : T.Node) : x.vertex (T.parent N) = Components.upper x.data (x.edge N) := by
  apply Subtype.ext
  exact Subset.antisymm
    (T.parent_le N (T:=x.vertex.symm (Components.upper x.data (x.edge N)))
      (Components.ascend x.data (x.edge N)))
    ((reconstruct x.data).parent_le (x.edge N) (T:=x.vertex (T.parent N)) (T.parent_above N))

theorem platform (hm : 2 ≤ m) (i : Option (Fin m)) :
    x.vertex (T.platform hm i) = (reconstruct x.data).platform hm i := by
  cases i with
  | none => rfl
  | some i =>
    apply Subtype.ext
    exact Subset.antisymm
      (T.leaf_le hm (V:=x.vertex.symm ((reconstruct x.data).leaf hm i))
        ((reconstruct x.data).mem_leaf hm i))
      ((reconstruct x.data).leaf_le hm (V:=x.vertex (T.leaf hm i)) (T.mem_leaf hm i))

end Positions

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
