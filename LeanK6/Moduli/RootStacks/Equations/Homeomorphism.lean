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

public import LeanK6.Moduli.RootStacks.Equations.Continuous

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open CategoryTheory

variable {U : Tree m} [Fact (2 ≤ m)] [NeZero r]

abbrev ArrowGraph (T U : Tree m) (r : ℕ) [NeZero r] :=
  {z : (chart T r).C × (chart U r).C × RootSpace.Arrows m r //
    z.2.2.src = interpret T r z.1 ∧ z.2.2.tgt = interpret U r z.2.1}

omit [NeZero r] in
theorem scale_cast {x x' : Slice T r ℂ} {y y' : Slice U r ℂ}
    (e : x = x') (g : y = y') (a : Slice.Arrow x' y') (k : Index m) :
    (show Slice.Arrow x y from by rw [e,g]; exact a).scale k = a.scale k := by
  cases e; cases g; rfl

theorem analyticArrow_scale (x : (arrowChart T U r).C) (k : Index m) :
    (analyticArrow x).scale k = ((arrowPoints T U r ℂ x).arrow.scale k : ℂ) :=
  congrArg Units.val (scale_cast (source_points x) (target_points x)
    (arrowPoints T U r ℂ x).arrow k)

def graph (x : (arrowChart T U r).C) : ArrowGraph T U r :=
  ⟨((source T U r).app x,(target T U r).app x,⟨_,_,analyticArrow x⟩),rfl,rfl⟩

theorem graph_continuous : Continuous (graph (T := T) (U := U) (r := r)) := by
  have s := regular_continuous (source T U r)
  have t := regular_continuous (target T U r)
  apply continuous_induced_rng.mpr
  exact s.prodMk (t.prodMk (RootSpace.arrows_continuous
    ((interpret T r).continuous.comp s) ((interpret U r).continuous.comp t) analyticArrow
    (fun i => (continuous_scale i).congr fun x => (analyticArrow_scale x i).symm)))

theorem graph_injective : Function.Injective (graph (T := T) (U := U) (r := r)) := by
  intro x y e
  apply (arrowPoints T U r ℂ).injective
  refine ArrowPoint.ext ?_ ?_
  · rw [← source_points,← source_points]
    exact congrArg (fun z : ArrowGraph T U r => chartPoints T r ℂ z.val.1) e
  · intro i
    change ((arrowPoints T U r ℂ x).arrow.scale (port U i) : ℂ) = _
    rw [← analyticArrow_scale]
    exact (congrArg (fun z : ArrowGraph T U r => z.val.2.2.hom.scale (port U i)) e).trans
      (analyticArrow_scale _ _)

theorem graph_ext {a b : ArrowGraph T U r} (h : a.val.1 = b.val.1)
    (k : a.val.2.1 = b.val.2.1)
    (p : ∀ i, a.val.2.2.hom.scale i = b.val.2.2.hom.scale i) : a = b := by
  refine Subtype.ext (Prod.ext h (Prod.ext k ?_))
  have s : a.val.2.2.src = b.val.2.2.src :=
    a.property.1.trans ((congrArg (interpret T r) h).trans b.property.1.symm)
  have t : a.val.2.2.tgt = b.val.2.2.tgt :=
    a.property.2.trans ((congrArg (interpret U r) k).trans b.property.2.symm)
  suffices ∀ (x y : RootSpace.Arrows m r), x.src = y.src → x.tgt = y.tgt →
      (∀ i, x.hom.scale i = y.hom.scale i) → x = y from this _ _ s t p
  rintro ⟨x,y,f⟩ ⟨x',y',g⟩ e d v
  change x = x' at e
  change y = y' at d
  subst x' y'
  exact congrArg (fun z : x ⟶ y => Orbifold.Arrow.mk x y z) (RootCurve.Arrow.ext v)

theorem graph_surjective : Function.Surjective (graph (T := T) (U := U) (r := r)) := by
  rintro ⟨⟨x,y,⟨a,b,f⟩⟩,e,g⟩
  change a = interpret T r x at e
  change b = interpret U r y at g
  subst a b
  let z : ArrowPoint T U r ℂ :=
    ⟨chartPoints T r ℂ x,chartPoints U r ℂ y,(Slice.chartArrows x y).symm f⟩
  obtain ⟨w,hw⟩ := (arrowPoints T U r ℂ).surjective z
  refine ⟨w,graph_ext ?_ ?_ ?_⟩
  · apply (chartPoints T r ℂ).injective
    exact (source_points w).trans (congrArg ArrowPoint.source hw)
  · apply (chartPoints U r ℂ).injective
    exact (target_points w).trans (congrArg ArrowPoint.target hw)
  · intro i
    change (analyticArrow w).scale i = f.scale i
    rw [analyticArrow_scale,hw]
    rfl

def graphEquiv (T U : Tree m) (r : ℕ) [NeZero r] :
    (arrowChart T U r).C ≃ ArrowGraph T U r :=
  Equiv.ofBijective graph ⟨graph_injective,graph_surjective⟩

def arrowComplex (T U : Tree m) (r : ℕ) [NeZero r] :
    (arrowChart T U r).C ≃ₜ ArrowGraph T U r where
  toEquiv := graphEquiv T U r
  continuous_toFun := graph_continuous
  continuous_invFun := by
    apply continuous_of_roots
    · refine continuous_subtypeVal.fst.congr ?_
      intro z
      exact congrArg (fun w : ArrowGraph T U r => w.val.1)
        ((graphEquiv T U r).apply_symm_apply z).symm
    · intro i
      have h : Continuous fun z : ArrowGraph T U r => z.val.2.2.hom.scale (port U i) :=
        (RootSpace.cont_scale _).comp continuous_subtypeVal.snd.snd
      refine h.congr fun z => ?_
      exact (congrArg (fun w : ArrowGraph T U r => w.val.2.2.hom.scale (port U i))
        ((graphEquiv T U r).apply_symm_apply z).symm).trans (analyticArrow_scale _ _)

end LeanK6.Divisibility.RootAlgebra
end
