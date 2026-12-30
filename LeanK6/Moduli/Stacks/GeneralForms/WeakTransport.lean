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

public import LeanK6.Moduli.Stacks.GeneralForms.Isometry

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


open MeasureTheory
variable {A : Orbifold.Atlas} {I : Type*}


variable [Fintype I] (C : I → Neighborhood A) (cover : ∀ x, ∃ i, x ∈ (C i).O)

include cover

theorem weak_equivariant {E L : LocalSystem A.Orb} (D : ∀ i, Density (C i) L)
    (T : FlatIso E L) (b : E.Z) (c : L.Z)
    (hb : WeakHarmonic C (fun i => (D i).pull T) b) (hc : WeakHarmonic C D c)
    (e : T.forward.pushH (E.classOf b) = L.classOf c) :
    c = T.forward.pushZ b :=
  WeakHarmonic.unique cover hc (WeakHarmonic.push T hb) e.symm

theorem weak_vanishes {E : LocalSystem A.Orb} (D : ∀ i, Density (C i) E)
    (b : E.Z) (hb : WeakHarmonic C D b) (e : E.classOf b = 0) :
    b = 0 := by
  obtain ⟨hf,hz⟩ := hb.exact_orthogonal b hb.toClosed e
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => (D i).pos b)).mp hz
  exact (forms_detect C cover E b hb.normalized (fun i => (hb.smooth i).regular)).mp
    (fun i => (D i).vanishing _ (hb.smooth i) (hf i) (h i (Finset.mem_univ i)))

section

variable {B : Type} [Groupoid.{0} B] (E : LocalSystem B) (b : E.Z)
    {F G : A.Orb ⥤ B} (α : F ⟶ G) (D : ∀ i, Density (C i) (E.pull G))
    (hf : WeakHarmonic C (fun i => (D i).pull (FlatIso.ofPath E α)) (E.pullZ F b))
    (hg : WeakHarmonic C D (E.pullZ G b))

include hf hg

theorem weak_homotopy : E.pullZ G b = (E.forward α).pushZ (E.pullZ F b) :=
  weak_equivariant C cover D (FlatIso.ofPath E α) _ _ hf hg (E.prism_class α (E.classOf b))

theorem weak_forms (i : I) (x : (C i).U) (v : (C i).V) :
    ((C i).plot.map G).form E b x v = E.parallel (α.app ((C i).plot.pt x))
      (((C i).plot.map F).form E b x v) :=
  ((C i).plot.flat_forms E b (E.forward α) (weak_homotopy C cover E b α D hf hg)
    x ((hf.smooth i).regular x x.property)).2 v

end

variable {B R : Orbifold.Atlas} (E : LocalSystem B.Orb) (b : E.Z)
    (M : Atlas.Family A R B) {d d' : R.Obj} (γ : R.vertex d ⟶ R.vertex d')
    (D : ∀ i, Density (C i) (E.pull (M.left d').induced))
    (ha : WeakHarmonic C (fun i => (D i).pull (FlatIso.ofPath E (M.tracks γ)))
      (E.pullZ (M.left d).induced b))
    (hb : WeakHarmonic C D (E.pullZ (M.left d').induced b))

include ha hb

theorem weak_slice (i : I) (x : (C i).U) (v : (C i).V) :
    ((C i).plot.map (M.left d').induced).form E b x v =
      E.parallel ((M.vertical ((C i).plot.pt x)).map γ)
        (((C i).plot.map (M.left d).induced).form E b x v) :=
  weak_forms C cover E b (M.tracks γ) D ha hb i x v

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]


theorem weak_lemma_4_1 (n : Normalized E b)
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B ((M.left d).onPoints.comp ξ) η x)
    (g : Change B ((M.left d').onPoints.comp ξ) ζ x)
    (hf : (chart (A:=B) η).RegularAt E b (f.φ x))
    (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x)) (v : V) :
    restriction E b ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E b ξ (M.left d) f v) :=
  restriction_flat E b ξ f g n hf hg (E.forward (M.tracks γ))
    (weak_homotopy C cover E b (M.tracks γ) D ha hb) v


end LeanK6.Divisibility.GeneralForms
end
