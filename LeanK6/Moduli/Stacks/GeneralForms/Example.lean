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

public import LeanK6.Moduli.Stacks.GeneralForms.Teardrop
public import LeanK6.Moduli.Stacks.GeneralForms.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms



namespace Teardrop
open Orbifold.WeightedLine
open scoped unitInterval

variable {A B D : Orbifold.Atlas}

theorem split (E : LocalSystem atlas.Orb) (F : A.Orb ⥤ atlas.Orb) : (E.pull F).Semisimple := by
  intro x W _
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl W
  refine ⟨U,hU,fun g v hv => ?_⟩
  change E.T (F.map g) v ∈ U
  rwa [(thin _ _).elim (F.map g) (𝟙 _),E.id]

theorem admissible (k : Representatives A.Orb) (r : Representatives atlas.Orb)
    (F : A.Orb ⥤ atlas.Orb) : k.Admissible r F where
  semisimple E _ := split E F
  pull E ss c := by rw [class_zero E c,map_zero,map_zero,map_zero,map_zero]

def path (d d' : Obj) : atlas.vertex d ⟶ atlas.vertex d' :=
  route d ≫ Groupoid.inv (route d')

theorem path_independent (d d' : Obj) (γ : atlas.vertex d ⟶ atlas.vertex d') :
    γ = path d d' := (thin _ _).elim _ _

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]


theorem family (M : Atlas.Family A atlas B) (d d' : Obj) (E : LocalSystem B.Orb) (ss : E.Semisimple)
    (c : E.H) {r : Representatives A.Orb} {k : Representatives B.Orb}
    (af : r.Admissible k (M.horizontal (atlas.vertex d)))
    (ag : r.Admissible k (M.horizontal (atlas.vertex d')))
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B ((M.left d).onPoints.comp ξ) η x) (g : Change B ((M.left d').onPoints.comp ξ) ζ x)
    (n : Normalized E (k.lift E ss c))
    (hf : (chart (A:=B) η).RegularAt E (k.lift E ss c) (f.φ x))
    (hg : (chart (A:=B) ζ).RegularAt E (k.lift E ss c) (g.φ x)) (v : V) :
    restriction E (k.lift E ss c) ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map (path d d'))
        (restriction E (k.lift E ss c) ξ (M.left d) f v) :=
  chart_lemma_4_1 E ξ ss c M f g (path d d') n hf hg af ag v

theorem as_source {ι : Type*} [Fintype ι] (C : ι → Neighborhood atlas)
    (cover : ∀ x, ∃ i, x ∈ (C i).O) (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    (F : atlas.Map B) (H : ∀ i, Density (C i) (E.pull F.induced))
    (h : WeakHarmonic C H (E.pullZ F.induced b))
    (ξ : C(V,Obj)) {x : V} {η : C(W,B.Obj)} (f : Change B (F.onPoints.comp ξ) η x)
    (hf : (chart (A:=B) η).RegularAt E b (f.φ x)) (v : V) :
    restriction E b ξ F f v = 0 := by
  refine ((pull_chart F ξ E b f n hf).2 v).symm.trans ?_
  change (chart (A:=atlas) ξ).form (E.pull F.induced) (E.pullZ F.induced b) x v = 0
  rw [weak_zero C cover _ H _ h]
  exact derivative_const 0 x v

end Teardrop


end LeanK6.Divisibility.GeneralForms
end
