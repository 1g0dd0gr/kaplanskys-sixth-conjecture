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

public import LeanK6.Moduli.RootStacks.Ratios.Trivialization

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)] {x y : Local m 1 S}
local notation "hm" => (Fact.out : 2 ≤ m)

theorem marking_input (p : x ⟶ y) (i : Fin m) :
    (scalar (change p) (𝟙 S) trivial trivial (.inl (some i)) : S.unop) =
      (entries x).slope ((tree y.index).marking hm (some i)) ((tree x.index).marking hm (some i)) :=
  (congrArg Units.val (change_weight p (.inl (some i)))).trans
    (Data.weight_input hm (Data.common_iff.mpr (entries_change p)) i)

theorem marking_output (p : x ⟶ y) :
    (scalar (change p) (𝟙 S) trivial trivial (.inl none) : S.unop) =
      (entries x).slope ((tree x.index).marking hm none) ((tree y.index).marking hm none) :=
  (congrArg Units.val (change_weight p (.inl none))).trans
    (Data.weight_output hm (Data.common_iff.mpr (entries_change p)))

theorem smoothing_change (p : x ⟶ y) (D : Cut m)
    (v : D.val ∈ (tree x.index).vertices) (w : D.val ∈ (tree y.index).vertices) :
    (scalar (change p) (𝟙 S) trivial trivial (.inr D) : S.unop) =
      (entries x).slope (axis (D.strand v)).low (axis (D.strand w)).low *
      (entries x).slope (axis (D.strand w)).high (axis (D.strand v)).high :=
  (congrArg Units.val (change_weight p (.inr D))).trans
    (Data.weight_node hm (Data.common_iff.mpr (entries_change p)) D v w)

theorem smoothing_parameter (x : Local m 1 S) (V : (tree x.index).Node) :
    coord ((model x).obj (𝟙 S) trivial) (.inr (Tree.cut V)) =
      (entries x).read (axis V).i (axis V).j (axis V).k := by
  have h : (entries x).Reads (axis V).i (axis V).j (axis V).k ((read x).base.normal V) :=
    Coarse.Reads.axis_normal (read x).base V
  rw [h.read_eq,model_coord,Coarse.section_node]
  rfl

theorem outside (x : Local m 1 S) (D : Cut m) (v : D.val ∉ (tree x.index).vertices) :
    coord ((model x).obj (𝟙 S) trivial) (.inr D) = 1 := by
  rw [model_coord,Coarse.section_outside _ D v,map_one]

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
