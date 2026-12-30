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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleDiagonal
public import LeanK6.Moduli.RootStacks.AnalyticComparison.SingleAtlas
public import LeanK6.Moduli.RootStacks.Equations.BundleSmooth
public import LeanK6.Moduli.RootStacks.Equations.BundleDiagonal
public import LeanK6.Moduli.RootStacks.Equations.Proper
public import LeanK6.Moduli.Stacks.StacksOverSchemes.SmoothProperStacks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Bundled
variable {m r : ℕ}

theorem atlas (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    IsAtlas (fun _ : Unit => diagonal m r) :=
  isAtlas_single (X:=rootStack m r) (diagonal m r) local_chart

theorem distinct (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Distinct (fun _ : Unit => diagonal m r) :=
  fun _ _ _ i j _ _ _ => Subsingleton.elim i j

theorem proper (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (rootStack m r).space.Proper :=
  ((atlas m r).proper_iff (distinct m r)).mpr
    ⟨fun _ => Bundle.finite m r,fun _ => Bundle.proper m r⟩

def dm (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : SmoothProperEtaleStack.{1,1} where
  X := rootStack m r
  I := Unit
  chart _ := diagonal m r
  atlas := atlas m r
  distinct := distinct m r
  dim _ := m - 2
  smooth _ := (Bundle.smooth m r Fact.out).algebraic
  rank _ := (Bundle.smooth m r Fact.out).tangentDim
  source _ := Bundle.source_etale m r
  target _ := Bundle.target_etale m r
  proper := proper m r

abbrev presentation (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] := (dm m r).part ()

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
