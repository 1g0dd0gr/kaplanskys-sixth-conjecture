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

public import LeanK6.Moduli.Stacks.Orbifolds.Prism
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open FundamentalGroupoid FundamentalGroupoidFunctor
open scoped ContinuousMap

namespace Space

variable {A : Type u} [TopologicalSpace A] {B : Type w} [TopologicalSpace B]
  {f g : C(A,B)} (E : LocalSystem (FundamentalGroupoid B))

theorem continuous_prism (H : f.Homotopy g) (c : E.H) :
    (E.forward (homotopicMapsNatIso H)).pushH (E.pullH (map f) c) = E.pullH (map g) c :=
  E.prism_class (homotopicMapsNatIso H) c

theorem continuous_homotopy (H : f.Homotopy g) (ss : E.Semisimple) (c : E.H)
    {a : Representatives (FundamentalGroupoid A)}
    {b : Representatives (FundamentalGroupoid B)}
    (hf : a.Admissible b (map f)) (hg : a.Admissible b (map g))
    {x y : A} (p : Path x y) :
    (b.lift E ss c).val _ _ (fromPath ⟦p.map g.continuous⟧) =
      E.parallel (fromPath ⟦H.evalAt x⟧) ((b.lift E ss c).val _ _ (fromPath ⟦p.map f.continuous⟧)) :=
  Representatives.along hf hg E ss c (homotopicMapsNatIso H) (fromPath ⟦p⟧)

variable {D : Type v} [TopologicalSpace D] (F : C(A × D,B))

def endpoint (d : D) : C(A,B) where
  toFun x := F (x,d)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)

def traverse {d d' : D} (γ : Path d d') : (endpoint F d).Homotopy (endpoint F d') where
  toFun t := F (t.2,γ t.1)
  continuous_toFun := F.continuous.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
  map_zero_left x := by rw [γ.source]; rfl
  map_one_left x := by rw [γ.target]; rfl

theorem lemma_4_1 (ss : E.Semisimple) (c : E.H) {d d' : D} (γ : Path d d')
    {a : Representatives (FundamentalGroupoid A)}
    {b : Representatives (FundamentalGroupoid B)}
    (hf : a.Admissible b (map (endpoint F d))) (hg : a.Admissible b (map (endpoint F d')))
    {x y : A} (p : Path x y) :
    (b.lift E ss c).val _ _ (fromPath ⟦p.map (endpoint F d').continuous⟧) =
      E.parallel (fromPath ⟦(traverse F γ).evalAt x⟧)
        ((b.lift E ss c).val _ _ (fromPath ⟦p.map (endpoint F d).continuous⟧)) :=
  continuous_homotopy E (traverse F γ) ss c hf hg p

end Space

end LeanK6.Divisibility.Orbifold
end
