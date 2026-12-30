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

public import LeanK6.Moduli.Stacks.Presentations.Equation
public import LeanK6.Moduli.Stacks.StackMaps.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.TwoMorphism
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

variable {A D Z : Presentation} {f g : Morphism A D Z} (η : TwoMorphism f g)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z)

def atSlice (d : D.atlas.Orb) : f.fiber kA kD d ⟶ g.fiber kA kD d :=
  letI := locally kA.normal
  letI := locally kD.normal
  CategoryTheory.Functor.whiskerLeft ((coordinate A.atlas D.atlas).horizontal d) η.induced

theorem component (d : D.Obj) (x : A.Obj) :
    (η.atSlice kA kD (D.atlas.vertex d)).app (A.atlas.vertex x) =
      Z.atlas.jump (η.arrow (f.mem (x,d)) (g.mem (x,d))) := rfl

theorem naturality_path {d d' : D.atlas.Orb} (γ : d ⟶ d') (x : A.atlas.Orb) :
    ((f.family kA kD).map γ).app x ≫ (η.atSlice kA kD d').app x =
      (η.atSlice kA kD d).app x ≫ ((g.family kA kD).map γ).app x := by
  let := locally kA.normal
  let := locally kD.normal
  exact η.induced.naturality (((coordinate A.atlas D.atlas).vertical x).map γ)

def compare : f.family kA kD ⟶ g.family kA kD where
  app := η.atSlice kA kD
  naturality _ _ γ := CategoryTheory.NatTrans.ext (funext fun x => η.naturality_path kA kD γ x)

def iso : f.family kA kD ≅ g.family kA kD :=
  NatIso.ofComponents (fun d => NatIso.ofComponents
    (fun x => asIso ((η.atSlice kA kD d).app x))
    (fun p => (η.atSlice kA kD d).naturality p))
    (fun γ => CategoryTheory.NatTrans.ext (funext fun x => η.naturality_path kA kD γ x))

variable (E : LocalSystem Z.atlas.Orb) (ss : E.Semisimple) (a : E.H)

def change (d : D.atlas.Orb) : (E.pull (f.fiber kA kD d)).Flat (E.pull (g.fiber kA kD d)) :=
  E.forward (η.atSlice kA kD d)

theorem change_parallel {d d' : D.atlas.Orb} (γ : d ⟶ d') (x : A.atlas.Orb)
    (v : E.fiber ((f.fiber kA kD d).obj x)) :
    (η.change kA kD E d').app x ((f.parallel kA kD E γ).app x v) =
      (g.parallel kA kD E γ).app x ((η.change kA kD E d).app x v) := by
  have h := congrArg (fun p => E.parallel p v) (η.naturality_path kA kD γ x)
  rw [E.parallel_comp,E.parallel_comp] at h
  exact h

theorem change_form (d : D.atlas.Orb) :
    g.pullForm kA kD kZ E ss a d =
      kA.normal.coefficientMap (η.change kA kD E d) (f.pullForm kA kD kZ E ss a d) :=
  (f.regular kA kD kZ d).homotopy E ss a (g.regular kA kD kZ d) (η.atSlice kA kD d)

end LeanK6.Divisibility.Algebraic.TwoMorphism
end
