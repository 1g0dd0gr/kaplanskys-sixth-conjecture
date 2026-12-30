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

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Equivalence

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

open CategoryTheory

namespace Models

namespace DiscreteModel

universe u v w
variable {T : Type u} [Category.{v} T] {I : Type w}
variable (code : T → I) (decode : I → T)
  (read : ∀ {X Y : T}, (X ⟶ Y) → code X = code Y)
  (write : ∀ {X Y : T}, code X = code Y → (X ⟶ Y))
  (unique : ∀ {X Y : T} (a b : X ⟶ Y), a = b)
  (right : ∀ i, code (decode i) = i)

def forward : T ⥤ Discrete I where
  obj X := ⟨code X⟩
  map a := Discrete.eqToHom (read a)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def restore : 𝟭 T ≅ forward code read ⋙ Discrete.functor decode :=
  NatIso.ofComponents
    (fun X => ⟨write (right (code X)).symm, write (right (code X)), unique _ _, unique _ _⟩)
    (fun _ => unique _ _)

def evaluate : Discrete.functor decode ⋙ forward code read ≅ 𝟭 (Discrete I) :=
  NatIso.ofComponents (fun x => eqToIso (congrArg Discrete.mk (right x.as)))
    (fun _ => Subsingleton.elim _ _)

def equivalence : T ≌ Discrete I where
  functor := forward code read
  inverse := Discrete.functor decode
  unitIso := restore code decode read write unique right
  counitIso := evaluate code decode read right
  functor_unitIso_comp _ := Subsingleton.elim _ _

end DiscreteModel

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
