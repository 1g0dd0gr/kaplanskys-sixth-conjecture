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

public import LeanK6.Moduli.Stacks.Uniformization.Pullback
public import LeanK6.Moduli.Stacks.Orbifolds.Restriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

variable (K : Normal B) (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H)

def canonicalForms : CanonicalForms A.Orb where
  Form := D.OneForm
  representative := D.omega
  push := fun t => D.push t
  natural := fun t s r b => D.natural t s r b

def holRestriction {F : A.Map B} (h : D.Hol K F) : D.canonicalForms.Restriction B.Orb where
  map := F.induced
  pullback L s b := h.pull L (K.omega L s b)
  semisimple L s := h.analytic.admissible.semisimple L s
  canonical L s b := h.canonical_form L s b

theorem equivariant {F G : A.Map B} (h : D.Hol K F) (k : D.Hol K G)
    (t : (E.pull F.induced).Flat (E.pull G.induced))
    (e : t.pushH (E.pullH F.induced a) = E.pullH G.induced a) :
    k.pull E (K.omega E ss a) = D.push t (h.pull E (K.omega E ss a)) :=
  (D.holRestriction K h).transport (D.holRestriction K k) E ss a t e

theorem homotopy {F G : A.Map B} (h : D.Hol K F) (k : D.Hol K G)
    (α : F.induced ⟶ G.induced) :
    k.pull E (K.omega E ss a) = D.push (E.forward α) (h.pull E (K.omega E ss a)) :=
  (D.holRestriction K h).homotopy (D.holRestriction K k) E ss a α

variable (M : Atlas.Family A C B) {d d' : C.Orb} (γ : d ⟶ d')
    (f : D.Hol K (M.left (C.point d))) (g : D.Hol K (M.left (C.point d')))

theorem lemma_4_1 :
    g.pull E (K.omega E ss a) = D.push (E.forward (M.tracks γ)) (f.pull E (K.omega E ss a)) :=
  D.homotopy K E ss a f g (M.tracks γ)

theorem formula (x : A.Orb) (v : D.E) :
    K.omega E ss a ((M.horizontal d').obj x) (g.tangentMap x v) =
      E.parallel ((M.vertical x).map γ)
        (K.omega E ss a ((M.horizontal d).obj x) (f.tangentMap x v)) :=
  DFunLike.congr_fun (congrFun (D.lemma_4_1 K E ss a M γ f g) x) v

end Normal

end LeanK6.Divisibility.Uniformization
end
