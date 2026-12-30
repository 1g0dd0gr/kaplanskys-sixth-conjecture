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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleAnalytic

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

variable {x y : Local m r complexPoint}

omit [NeZero r] in
theorem pack_ext {a b c d : Moduli.RootCurve m r} (p : a ⟶ b) (q : c ⟶ d)
    (hs : a = c) (ht : b = d) (h : ∀ k, p.scale k = q.scale k) : pack p = pack q := by
  subst c d
  exact congrArg pack (Moduli.RootCurve.Arrow.ext h)

theorem chart_edge (p : x ⟶ y) :
    coordinates (chartArrows m r ⟨x.index,y.index,edge p⟩) =
      (normalPoint x,normalPoint y,pack (Slice.Arrow.complex p)) := by
  have hs : (source (tree x.index) (tree y.index) r).app (edge p) = point x := by
    apply (RootAlgebra.chartPoints _ _ _).injective
    rw [source_points,edge_apply,chart_point]
  have ht : (target (tree x.index) (tree y.index) r).app (edge p) = point y := by
    apply (RootAlgebra.chartPoints _ _ _).injective
    rw [target_points,edge_apply,chart_point]
  refine Prod.ext (congrArg (Sigma.mk x.index) hs)
    (Prod.ext (congrArg (Sigma.mk y.index) ht) (pack_ext (analyticArrow (edge p)) _ ?_ ?_ ?_))
  · exact congrArg (interpret (tree x.index) r) hs
  · exact congrArg (interpret (tree y.index) r) ht
  intro k
  rw [analyticArrow_scale,edge_apply]
  rfl

def unpair {I J : Type} {A : I × J → Type} [∀ i, TopologicalSpace (A i)] :
    (Σ i : I, Σ j : J, A (i,j)) ≃ₜ (Σ t : I × J, A t) where
  toFun x := ⟨(x.1,x.2.1),x.2.2⟩
  invFun y := ⟨y.1.1,y.1.2,y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_sigma fun _ => continuous_sigmaMk
  continuous_invFun := continuous_sigma fun t =>
    (continuous_sigmaMk (σ:=fun i => Σ j, A (i,j)) (i:=t.1)).comp
      (continuous_sigmaMk (σ:=fun j => A (t.1,j)) (i:=t.2))

def arrowHomeo (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    AffineArrows m r ≃ₜ (Bundle.arrows m r).C :=
  (unpair (A:=fun z => (Bundle.Pair (m:=m) r z).C)).trans (Gather.complex _)

theorem arrowHomeo_chart (i j : TreeIndex m) (a : (Bundle.Pair r (i,j)).C) :
    arrowHomeo m r ⟨i,j,a⟩ = (Bundle.arrowIn r i j).app a := rfl

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
