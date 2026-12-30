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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleAtlasComparison
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleTopology
public import LeanK6.Moduli.RootStacks.Equations.GatherComplex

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

open Algebraic RootAlgebra SiteCover Topology

namespace Bundled
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

def objectHomeo (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    FiniteNormal m r ≃ₜ (diagonal m r).U.C :=
  Gather.complex (Bundle.Object (m:=m) r)

def normalPoint (x : Local m r complexPoint) : FiniteNormal m r :=
  ⟨x.index,point x⟩

theorem objectHomeo_point (x : Local m r complexPoint) : objectHomeo m r (normalPoint x) = embed x :=
  rfl

theorem chartObject_point (x : Local m r complexPoint) :
    evaluate.obj (chartObject (normalPoint x)) = x := coordinate_point x

def localPoint (z : (diagonal m r).U.C) : Local m r complexPoint :=
  evaluate.obj ((diagonal m r).a.obj z)

theorem localPoint_eq (z : (diagonal m r).U.C) : embed (localPoint z) = z :=
  chart_eq (m:=m) (r:=r) (S:=complexPoint) z (𝟙 complexPoint)
    ((roots m r).supported (lift (m:=m) (r:=r) (S:=complexPoint) z))

theorem objectHomeo_symm (z : (diagonal m r).U.C) :
    (objectHomeo m r).symm z = normalPoint (localPoint z) :=
  (objectHomeo m r).symm_apply_eq.mpr (localPoint_eq z).symm

theorem realized (z : (diagonal m r).U.C) :
    curve ((diagonal m r).a.obj z) = analyticBase m r ((objectHomeo m r).symm z) := by
  rw [objectHomeo_symm]
  change (read (localPoint z)).frame.curve =
    (read (evaluate.obj (chartObject (normalPoint (localPoint z))))).frame.curve
  rw [chartObject_point]

def realization (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    C((diagonal m r).U.C,Moduli.RootCurve m r) :=
  ⟨fun z => curve ((diagonal m r).a.obj z),
    ((analyticBase m r).continuous.comp (objectHomeo m r).symm.continuous).congr
      (fun z => (realized z).symm)⟩

theorem realization_eq : realization m r =
    (analyticBase m r).comp (objectHomeo m r).symm.toContinuousMap :=
  ContinuousMap.ext realized

theorem covers (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    RootComparison.Covers (RootSpace.atlas m r) (realization m r) := by
  rw [realization_eq]
  intro x
  obtain ⟨u,o,h,s,p,hp⟩ := Etale.covers m r x
  let g := (objectHomeo m r).toContinuousMap.comp s
  have e (t : u) :
      ((analyticBase m r).comp (objectHomeo m r).symm.toContinuousMap) (g t) =
        analyticBase m r (s t) :=
    congrArg (analyticBase m r) ((objectHomeo m r).symm_apply_apply (s t))
  refine ⟨u,o,h,g,fun t => eqToHom (e t) ≫ p t,hp.congr ?_⟩
  intro t
  have k := Span.Match.pack_cast (e t) rfl (p t)
  rw [eqToHom_refl,Category.comp_id] at k
  exact k.symm

abbrev Realization (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  Reindex.atlas (RootSpace.atlas m r) (realization m r)

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
