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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchProjection
public import LeanK6.Moduli.RootStacks.Metrics.Curves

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

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Bundled

abbrev evaluation (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  ((dm m r).rep ()).chart.points

abbrev projection (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  evaluation m r ⋙ evaluateCurve m r

abbrev chosen (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] := (objectMap m r).symm

def liftArrow {x y : (Bundled.presentation m r).Obj} (p : x ⟶ y) :
    chosen m r x ⟶ chosen m r y :=
  (homMap (chosen m r x) (chosen m r y)).symm p

theorem liftArrow_eq {x y : (Bundled.presentation m r).Obj} (p : x ⟶ y) :
    (modelMap m r).base.map (liftArrow p) = p :=
  (homMap (chosen m r x) (chosen m r y)).apply_symm_apply p

theorem read_arrow {x y : (Bundled.presentation m r).Obj} (p : x ⟶ y) :
    RootMetric.arrow ((Bundled.presentation m r).raw p) = pack ((projection m r).map p) := by
  let a : ModelArrows m r := ⟨chosen m r x,chosen m r y,liftArrow p⟩
  have e : (Bundled.presentation m r).raw p = arrows m r a :=
    congrArg (Bundled.presentation m r).raw (liftArrow_eq p).symm
  rw [e,RootMetric.arrow,Homeomorph.symm_apply_apply]
  rfl

def projected (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Orbifold.Atlas.Map (Bundled.presentation m r).atlas (RootSpace.atlas m r) where
  base := projection m r
  objects := (RootMetric.baseCurve m r).continuous
  arrows := (RootMetric.arrow_cont.comp (Bundled.presentation m r).continuous_code).congr
    (fun p => read_arrow p.hom)

theorem over_jump {x y : (Bundled.presentation m r).Obj} (p : x ⟶ y) :
    RootSpace.jump ((projection m r).map p) ≫ RootMetric.overChart y =
      RootMetric.overChart x ≫
        (RootMetric.curves m r).map ((Bundled.presentation m r).atlas.jump p) := by
  let f := Reindex.chart (RootSpace.atlas m r) (realization m r)
  have h := congrArg (fun w => f.induced.map w) ((refinement m r).up_jump (liftArrow p))
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    f.map_jump,(refinement m r).proj.map_jump] at h
  have hu : (refinement m r).proj.base.map (liftArrow p) = p := liftArrow_eq p
  rw [hu] at h
  exact h

def projectionIso (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (projected m r).induced ≅ RootMetric.curves m r :=
  NatIso.ofComponents
    (fun x => asIso (RootMetric.overChart ((Bundled.presentation m r).atlas.point x))) (by
      intro a b p
      refine (Bundled.presentation m r).atlas.naturality (F:=(projected m r).induced)
        (G:=RootMetric.curves m r)
        (fun x => RootMetric.overChart ((Bundled.presentation m r).atlas.point x)) ?_ ?_ p
      · intro x y q
        obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
        rw [(projected m r).map_segment]
        exact RootMetric.over_segment q
      · intro x y f
        rw [(projected m r).map_jump]
        exact over_jump f)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
