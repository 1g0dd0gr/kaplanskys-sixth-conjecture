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
public import LeanK6.Moduli.RootStacks.Transfer.Full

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
open Algebraic Algebraic.Fibered
universe u v
variable {A D Z : PositiveFormStack.{u,v}} (f : A.Map D Z) (i : A.I)

local notation "F" => PositiveFormStack.asMap f
local notation "π₀" => SmoothProperMetricStack.includePart (Stack.dm (PositiveFormStack.stack A)) i

open PositiveFormStack.Points

theorem inverse_square {X : Type*} [Groupoid X] {a b c d : X}
    {p : a ⟶ b} {q : c ⟶ d} {i : a ⟶ c} {j : b ⟶ d}
    (e : p ≫ j = i ≫ q) : q ≫ inv j = inv i ≫ p := by
  apply (cancel_epi i).mp
  rw [← Category.assoc,← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id,
    IsIso.hom_inv_id_assoc]

variable (E : LocalSystem Z.Orb) (s : E.Semisimple) (a : E.H)
    {d e : D.points} (γ : D.stack.Path d e)

include s

theorem along_points :
    Equation (A.stack.dm.normal i) E a (Functor.whiskerLeft
      (((model A).proj i) ⋙ A.stack.toOrb) (Stack.trajectory (F) γ)) := by
  have t : (E.pull Z.stack.toOrb).Semisimple := fun x =>
    (s _).onto (f:=Z.stack.toOrb.mapVertexGroup x) (fun g => Z.stack.toOrb.map_surjective g)
  have p := post Z.stack.toOrb E a (on_points f i _ t (E.pullH Z.stack.toOrb a) γ)
  apply p.square (Functor.whiskerLeft ((model A).proj i) (Stack.complexComparison (F) d).inv)
    (Functor.whiskerLeft ((model A).proj i) (Stack.complexComparison (F) e).inv)
  intro x
  exact inverse_square (Stack.complexComparison_naturality (F) γ (((model A).proj i).obj x))

theorem on_chart :
    Equation (A.stack.dm.normal i) E a
      (Functor.whiskerLeft (π₀) (Stack.trajectory (F) γ)) := by
  let t := Functor.whiskerLeft (π₀) A.stack.complexEquivalence.counitIso.hom
  have p := along_points f i E s a γ
  apply p.square
    (Functor.whiskerRight t (Stack.slice (F) (D.stack.asVertex.obj d)))
    (Functor.whiskerRight t (Stack.slice (F) (D.stack.asVertex.obj e)))
  intro x
  exact ((Stack.trajectory (F) γ).naturality (t.app x)).symm

end LeanK6.Divisibility.RootTransfer
end
