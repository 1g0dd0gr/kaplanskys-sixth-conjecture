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

public import LeanK6.InvariantTensors.OrbitClosure.Gauge
public import LeanK6.InvariantTensors.StructureConstants.Polynomial
public import LeanK6.InvariantTensors.StructureConstants.Cell
public import LeanK6.InvariantTensors.StructureConstants.Symbol
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Identity

/-! # Associators as mixed tensors indexed by the intermediate simples -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

def assoc (x : D.Entry F → k) : F.Associator k where
  m a b c d := Matrix.of fun j i =>
    x ⟨.assoc a b c d i.1 j.1 false,two F.n (b,c,j.1) (a,j.1,d) j.2,
      two F.n (a,b,i.1) (i.1,c,d) i.2⟩
  inv a b c d := Matrix.of fun i j =>
    x ⟨.assoc a b c d i.1 j.1 true,two F.n (a,b,i.1) (i.1,c,d) i.2,
      two F.n (b,c,j.1) (a,j.1,d) j.2⟩

theorem assoc_regular : RegularAssoc (D.assoc (k := k) F) :=
  ⟨fun _ _ _ _ _ _ => reg_entry _,fun _ _ _ _ _ _ => reg_entry _⟩

theorem assoc_cell (x : D.Entry F → k) (a b c d e f : S) :
    cell ((D.assoc F x).m a b c d) f e =
      (layer F.n D.src D.tgt x (.assoc a b c d e f false)).submatrix
        (two F.n (b,c,f) (a,f,d)) (two F.n (a,b,e) (e,c,d)) := rfl

theorem inv_cell (x : D.Entry F → k) (a b c d e f : S) :
    cell ((D.assoc F x).inv a b c d) e f =
      (layer F.n D.src D.tgt x (.assoc a b c d e f true)).submatrix
        (two F.n (a,b,e) (e,c,d)) (two F.n (b,c,f) (a,f,d)) := rfl

theorem assoc_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (a b c d : S) :
    (D.assoc F (transformed F.n D.src D.tgt x g)).m a b c d =
      F.rightAct g a b c d * (D.assoc F x).m a b c d * F.leftAct (LeanK6.Closure.flip F.n g) a b c d := by
  apply cell_ext
  intro f e
  rw [assoc_cell,transformed_layer,Rules.rightAct,Rules.leftAct,cell_action,assoc_cell]
  exact move_two F.n (b,c,f) (a,f,d) (a,b,e) (e,c,d)
    (mats F.n g true) (mats F.n g false) _

theorem inv_move (x : D.Entry F → k) (g : GaugeIndex F.n → k) (a b c d : S) :
    (D.assoc F (transformed F.n D.src D.tgt x g)).inv a b c d =
      F.leftAct g a b c d * (D.assoc F x).inv a b c d * F.rightAct (LeanK6.Closure.flip F.n g) a b c d := by
  apply cell_ext
  intro e f
  rw [inv_cell,transformed_layer,Rules.leftAct,Rules.rightAct,cell_action,inv_cell]
  exact move_two F.n (a,b,e) (e,c,d) (b,c,f) (a,f,d)
    (mats F.n g true) (mats F.n g false) _

theorem tensor_fixed (x : D.Entry F → k) (g : GaugeIndex F.n → k) (hg : IsGauge F.n g)
    (hx : transformed F.n D.src D.tgt x g = x) :
    F.TensorStructure (D.assoc F x) g := by
  refine ⟨hg,fun a b c d => ?_⟩
  have he := D.assoc_move F x g a b c d
  rw [hx] at he
  have hi : F.leftAct (LeanK6.Closure.flip F.n g) a b c d * F.leftAct g a b c d = 1 :=
    action_inverse _ _ _ _ _ fun i => hg i false
  have hh := congrArg (fun A => A * F.leftAct g a b c d) he
  rw [Matrix.mul_assoc _ (F.leftAct _ _ _ _ _),hi,Matrix.mul_one] at hh
  exact hh.symm

end LeanK6.Structure.Shape
