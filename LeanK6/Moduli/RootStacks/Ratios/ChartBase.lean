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

public import LeanK6.Moduli.RootStacks.Ratios.RatioLine
public import LeanK6.Moduli.RootStacks.Ratios.LineStack
public import LeanK6.Moduli.UniversalCurve.StableFamilies.CurveCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 45000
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
variable [Fact (2 ≤ m)]

def canonical (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    Discrete (CrossRatios m S) ⥤ Bundle m S :=
  Discrete.functor fun x => fromFamily (Models.readFamily Fact.out x)

def lift (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    Discrete (CrossRatios m S) ⥤ Section (roots m 1) S :=
  Discrete.functor fun x => Ordinary.sectionOf (Models.readFamily Fact.out x)

abbrev chartRep (x : Discrete (CrossRatios m S)) := (lift m S).obj x

theorem chartRep_value (x : Discrete (CrossRatios m S)) : (underlying (chartRep x)).value = x.as :=
  (Ordinary.section_value (Models.readFamily Fact.out x.as)).trans (Models.readFamily_eq Fact.out _)

def select (X : Section (roots m 1) S) :
    chartRep ((forget m 1 S).obj X) ⟶ X :=
  Ordinary.descend ((Family.eq_iff _ _).mp (chartRep_value ((forget m 1 S).obj X)))

def chooseIso (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    forget m 1 S ⋙ lift m S ≅ 𝟭 (Section (roots m 1) S) :=
  NatIso.ofComponents (fun X => asIso (select X)) (fun _ => Ordinary.thin _ _)

def presentedIso (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    canonical m S ≅ lift m S ⋙ bundle m 1 S :=
  Discrete.natIso fun x => eqToIso (fromFamily_eq (Models.readFamily Fact.out x.as))

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
