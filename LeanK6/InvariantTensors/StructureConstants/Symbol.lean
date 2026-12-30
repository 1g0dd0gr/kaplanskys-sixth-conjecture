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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Average
public import Mathlib.Tactic.DeriveFintype

/-! # The finite marked trivalent tuple in §5.4

The tensor label is a triple of simples, including triples of multiplicity
zero. The corresponding GL on the zero space is trivial. The Boolean in
each symbol selects a constraint or its inverse, or a cup or its opposite cap.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit

inductive Mark (S : Type)
  | left (a : S)
  | right (a : S)
  | cup (a : S)
  | opposite (a : S)
deriving Fintype

inductive Symbol (S : Type)
  | assoc (a b c d e f : S) (back : Bool)
  | braid (a b c : S) (back : Bool)
  | marked (m : Mark S) (back : Bool)

instance {S : Type} [Finite S] : Finite (Symbol S) := by
  let f : ((S × S × S × S × S × S × Bool) ⊕ (S × S × S × Bool) ⊕ (Mark S × Bool)) → Symbol S
    | .inl (a,b,c,d,e,f,r) => .assoc a b c d e f r
    | .inr (.inl (a,b,c,r)) => .braid a b c r
    | .inr (.inr (m,r)) => .marked m r
  letI := Fintype.ofFinite S
  apply Finite.of_surjective f
  rintro (⟨a,b,c,d,e,f,r⟩|⟨a,b,c,r⟩|⟨m,r⟩)
  · exact ⟨.inl (a,b,c,d,e,f,r),rfl⟩
  · exact ⟨.inr (.inl (a,b,c,r)),rfl⟩
  · exact ⟨.inr (.inr (m,r)),rfl⟩

structure Shape (S : Type) where
  unit : S
  dual : S → S

namespace Shape
variable {S : Type} (D : Shape S)

def label : Mark S → Label S
  | .left a => (D.unit,a,a)
  | .right a => (a,D.unit,a)
  | .cup a => (a,D.dual a,D.unit)
  | .opposite a => (D.dual a,a,D.unit)

def src : Symbol S → List (Label S)
  | .assoc a b c d e _ false => [(a,b,e),(e,c,d)]
  | .assoc a b c d _ f true => [(b,c,f),(a,f,d)]
  | .braid a b c false => [(a,b,c)]
  | .braid a b c true => [(b,a,c)]
  | .marked _ false => []
  | .marked m true => [D.label m]

def tgt : Symbol S → List (Label S)
  | .assoc a b c d _ f false => [(b,c,f),(a,f,d)]
  | .assoc a b c d e _ true => [(a,b,e),(e,c,d)]
  | .braid a b c false => [(b,a,c)]
  | .braid a b c true => [(a,b,c)]
  | .marked m false => [D.label m]
  | .marked _ true => []

variable [Fintype S] (F : Rules S)
abbrev Entry := Coefficient F.n D.src D.tgt

end Shape
end LeanK6.Structure
