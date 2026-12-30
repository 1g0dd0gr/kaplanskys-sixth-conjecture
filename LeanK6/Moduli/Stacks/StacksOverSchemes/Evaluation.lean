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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.CanonicalPullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v

namespace PositiveFormStack.Points
open Orbifold

variable {A : PositiveFormStack.{u,v}}

theorem evaluate_injective (E : System A) : Function.Injective (evaluate E) := by
  intro η θ h
  have equal (x : A.points) (u : A.tangent x) : A.evalJet η x u = A.evalJet θ x u := by
    let y := A.stack.complexPoints.obj x
    let p := (A.stack.fromAtlasInverse E).app y
    have k := (A.stack.fromAtlas_iso E).1 y
    exact (k _).symm.trans ((congrArg p (congrFun (congrFun h x) u)).trans (k _))
  funext i
  apply Subtype.ext
  funext a
  apply LinearMap.ext
  intro v
  let z : A.stack.dm.atlas.Obj := ⟨i,(A.part i).atlas.point a⟩
  let x := A.stack.evaluate.obj z
  let e : A.stack.evaluate.obj z ⟶ x := 𝟙 x
  let u := (A.rep z.1).chart.deform e ((A.metric z.1).jetEquiv z.2 v)
  let g := A.stack.dm.atlas.jump (A.stack.equivalence.unitIso.hom.app z ≫
    A.stack.equivalence.inverse.map e)
  exact ((A.stack.toAtlas E).parallel g).injective
    ((A.evalJet_deform η x z e v).symm.trans ((equal x u).trans (A.evalJet_deform θ x z e v)))

theorem evaluate_ext {E : System A} {η θ : Form A E}
    (h : ∀ x u, evaluate E η x u = evaluate E θ x u) : η = θ :=
  evaluate_injective E (funext fun x => funext (h x))

theorem evaluate_coefficientMap {E L : System A} (P : E.Flat L) (η : Form A E) :
    evaluate L (A.stack.dm.coefficientMap (onAtlas P) η) =
      applyFlat P (evaluate E η) := by
  funext x u
  exact (P.natural (A.stack.complexEquivalence.unitIso.hom.app (A.stack.complexPoints.obj x))
    (A.evalJet η x u)).symm

theorem eq_coefficientMap_iff {E L : System A} (P : E.Flat L) (η : Form A E) (θ : Form A L) :
    θ = A.stack.dm.coefficientMap (onAtlas P) η ↔
      evaluate L θ = applyFlat P (evaluate E η) := by
  rw [← evaluate_coefficientMap]
  exact (evaluate_injective L).eq_iff.symm

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
