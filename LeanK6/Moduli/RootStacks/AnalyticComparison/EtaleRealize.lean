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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleModel
public import LeanK6.Moduli.RootStacks.AnalyticComparison.Reindex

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

open RootAlgebra Algebraic SiteCover
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

def arrowRead (x y : (base m r).fiber ℂ) : (x ⟶ y) ≃ (curve x ⟶ curve y) :=
  ((onPoints m r).fullyFaithfulInverse.homEquiv).trans
    (Slice.Arrow.complexEquiv (read (evaluate.obj x)) (read (evaluate.obj y)))

theorem arrowRead_id (x : (base m r).fiber ℂ) : arrowRead x x (𝟙 _) = 𝟙 _ := by
  change Slice.Arrow.complex (evaluate.map (𝟙 x)) = _
  rw [evaluate.map_id]
  exact Slice.Arrow.complex_id _

theorem arrowRead_comp {x y z : (base m r).fiber ℂ} (a : x ⟶ y) (b : y ⟶ z) :
    arrowRead x z (a ≫ b) = arrowRead x y a ≫ arrowRead y z b := by
  change Slice.Arrow.complex (evaluate.map (a ≫ b)) = _
  rw [evaluate.map_comp]
  exact Slice.Arrow.complex_join _ _

def evaluateCurve (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (base m r).fiber ℂ ⥤ Moduli.RootCurve m r where
  obj := curve
  map := arrowRead _ _
  map_id := arrowRead_id
  map_comp := arrowRead_comp

def fullCurve : (evaluateCurve m r).FullyFaithful where
  preimage {x y} p := (arrowRead x y).symm p
  map_preimage {x y} p := (arrowRead x y).apply_symm_apply p
  preimage_map {x y} p := (arrowRead x y).symm_apply_apply p

theorem covers (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Covers (RootSpace.atlas m r) (analyticBase m r) := by
  rw [analytic_eq]
  intro x
  obtain ⟨u,op,h,s,a,e⟩ := finite_sections x
  exact ⟨u,op,h,s,a,RootSpace.arrows_continuous
    ((finiteBase m r).continuous.comp s.continuous) continuous_subtypeVal a e⟩

abbrev Presentation (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  Reindex.atlas (RootSpace.atlas m r) (analyticBase m r)

abbrev obj (x : (Presentation m r).Obj) := chartObject x.val

def inclusion (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Presentation m r).Obj ⥤ (base m r).fiber ℂ where
  obj := obj
  map {x y} p := (arrowRead (obj x) (obj y)).symm p
  map_id x := (arrowRead (obj x) (obj x)).symm_apply_eq.mpr (arrowRead_id (obj x)).symm
  map_comp {x y z} a b := by
    apply (arrowRead _ _).symm_apply_eq.mpr
    rw [arrowRead_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

def fullInclusion : (inclusion m r).FullyFaithful where
  preimage {x y} p := arrowRead (obj x) (obj y) p
  map_preimage {x y} p := (arrowRead (obj x) (obj y)).symm_apply_apply p
  preimage_map {x y} p := (arrowRead (obj x) (obj y)).apply_symm_apply p

theorem onto (x : Moduli.RootCurve m r) : ∃ y : (Presentation m r).Obj, Nonempty (curve (obj y) ⟶ x) := by
  obtain ⟨u,_,h,s,a,_⟩ := covers m r x
  exact ⟨⟨s ⟨x,h⟩⟩,⟨a ⟨x,h⟩⟩⟩

instance inclusion_equivalence : (inclusion m r).IsEquivalence where
  faithful := (fullInclusion (m:=m) (r:=r)).faithful
  full := (fullInclusion (m:=m) (r:=r)).full
  essSurj := ⟨fun x => by
    obtain ⟨y,⟨a⟩⟩ := onto (curve x)
    exact ⟨y,⟨asIso ((arrowRead (obj y) x).symm a)⟩⟩⟩

def presented (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Presentation m r).Obj ≌ (rootStack m r).space.fiber ℂ :=
  (inclusion m r).asEquivalence

end LeanK6.Divisibility.RootComparison.Etale
end
