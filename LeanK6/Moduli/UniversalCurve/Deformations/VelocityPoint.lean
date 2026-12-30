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

public import LeanK6.Moduli.UniversalCurve.Deformations.Velocity
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineRigidPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.Velocity

open Universal ProjectiveLine ProjectiveLine.Fixing

variable {K : Type} [Field K] [Algebra ℂ K] {A : SchemeOver}
variable {F : A ⟶ line (spec K)} (v : Velocity F)

theorem value_eq {T : Site} {f f' : T ⟶ spec K} {u u' : space T ⟶ A} {b : Bool}
    {z z' : T.unop} (h : u ≫ F = (ofPair f (Universal.parameter b z)).val)
    (h' : u' ≫ F = (ofPair f' (Universal.parameter b z')).val)
    (a : f = f') (c : u = u') (k : z = z') :
    v.value f u b z h = v.value f' u' b z' h' := by
  subst f' u' z'
  rfl

abbrev atPoint (u : space (spec K) ⟶ A) (b : Bool) (z : K)
    (h : u ≫ F = Geometry.constant (Universal.parameter b z)) : K :=
  v.value (𝟙 (spec K)) u b z h

def variablePoint (K : Type) [Field K] [Algebra ℂ K] (a : Bool) :
    space (ProjectiveLine.affine (spec K)) ⟶ line (spec K) :=
  (ofPair (origin (spec K)) (Universal.parameter a (Polynomial.X : Polynomial K))).val

theorem variable_base (K : Type) [Field K] [Algebra ℂ K] (a : Bool) :
    variablePoint K a ≫ proj (spec K) = send (origin (spec K)) :=
  (ofPair (origin (spec K)) _).property

theorem variable_point (x : K) (a : Bool) :
    send (evaluateAt x) ≫ variablePoint K a =
      Geometry.constant (Universal.parameter a x) := by
  change send (evaluateAt x) ≫ valueAt (origin (spec K))
    (Universal.parameter a (Polynomial.X : Polynomial K)) = _
  rw [ProjectiveLine.Fixing.pull,evaluateAt_base,parameter_map]
  change Geometry.constant (Universal.parameter a (Polynomial.X.eval x)) = _
  rw [Polynomial.eval_X]

theorem sample (u : space (ProjectiveLine.affine (spec K)) ⟶ A)
    (b : Bool) (p : Polynomial K)
    (h : u ≫ F = (ofPair (origin (spec K)) (Universal.parameter b p)).val)
    (x : K) (w : space (spec K) ⟶ A) (z : K)
    (k : w ≫ F = Geometry.constant (Universal.parameter b z))
    (e : send (evaluateAt x) ≫ u = w) (l : p.eval x = z) :
    v.atPoint w b z k = Polynomial.eval x (v.value (origin (spec K)) u b p h : Polynomial K) := by
  let g := evaluateAt x
  have t : (send g ≫ u) ≫ F =
      (ofPair (g ≫ origin (spec K)) (Universal.parameter b (g.unop.hom p))).val := by
    rw [Category.assoc,h]
    change send g ≫ valueAt (origin (spec K)) (Universal.parameter b p) = _
    rw [ProjectiveLine.Fixing.pull,parameter_map]
    rfl
  exact (v.value_eq k t (evaluateAt_base x).symm e.symm l.symm).trans
    (v.natural (origin (spec K)) u b p h g t)

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
