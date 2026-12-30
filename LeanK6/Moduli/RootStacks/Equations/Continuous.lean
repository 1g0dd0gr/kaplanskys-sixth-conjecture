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

public import LeanK6.Moduli.RootStacks.Equations.Atlas
public import Mathlib.Topology.ContinuousMap.Units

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

variable {U : Tree m} {Y : Type} [TopologicalSpace Y]

abbrev ev (y : Y) : C(Y,ℂ) →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ y

theorem continuous_pt {A : Affine} (f : Y → A.C) :
    Continuous f ↔ ∃ u : A.Pt C(Y,ℂ), ∀ y, Affine.push (ev y) u = f y := by
  constructor
  · intro h
    let g : A.I → C(Y,ℂ) := fun i => ⟨fun y => (f y).val i,(continuous_apply i).comp h.subtypeVal⟩
    have e : g ∈ A.locus C(Y,ℂ) := by
      intro j
      apply ContinuousMap.ext
      intro y
      change ev y (aeval g (A.eqn j)) = 0
      rw [comp_aeval_apply]
      exact (f y).property j
    exact ⟨⟨g,e⟩,fun _ => rfl⟩
  · rintro ⟨u,e⟩
    apply Continuous.congr _ e
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => (u.val i).continuous

theorem regular_continuous {A B : Affine} (g : Regular A B) : Continuous g.map := by
  obtain ⟨u,e⟩ := (continuous_pt (A := A) id).mp continuous_id
  exact (continuous_pt _).mpr ⟨g.app u,fun y => by rw [g.push_app,e]; rfl⟩

variable [Fact (2 ≤ m)] [NeZero r]

theorem continuous_scale (k : Index m) :
    Continuous fun x : (arrowChart T U r).C =>
      ((arrowPoints T U r ℂ x).arrow.scale k : ℂ) := by
  obtain ⟨u,e⟩ := (continuous_pt (A := arrowChart T U r) id).mp continuous_id
  have h := ((arrowPoints T U r C((arrowChart T U r).C,ℂ) u).arrow.scale k).val.continuous
  refine h.congr fun x => ?_
  change ((ArrowPoint.push (ev x) (arrowPoints T U r _ u)).arrow.scale k : ℂ) = _
  rw [← arrow_natural,e]; rfl

theorem assemble {a : Y → ArrowPoint T U r ℂ} {x : Slice T r C(Y,ℂ)}
    (e : ∀ y, x.push (ev y).toRingHom = (a y).source)
    (h : ∀ i, Continuous fun y => ((a y).root i : ℂ)) :
    ∃ u : ArrowPoint T U r C(Y,ℂ), ∀ y, ArrowPoint.push (ev y) u = a y := by
  have b (y : Y) : x.base.push (ev y).toRingHom = (a y).source.base := by
    rw [← Slice.base_push,e]
  have o : x.base.Meets U := by
    apply (ContinuousMap.isUnit_iff_forall_isUnit _).mpr
    intro y
    change IsUnit ((ev y).toRingHom ((overlap T U).val x.base))
    rw [Test.map,b]
    exact (a y).arrow.base.meets
  let p (i : Port U) : C(Y,ℂ) := ⟨fun y => (a y).root i,h i⟩
  have u (i : Port U) : IsUnit (p i) :=
    (p i).isUnit_iff_forall_isUnit.mpr fun y => ((a y).root i).isUnit
  have g (i : Port U) : (u i).unit ^ r = x.base.link Fact.out o (port U i) := by
    apply Units.ext
    apply ContinuousMap.ext
    intro y
    change ((a y).root i : ℂ) ^ r =
      ((Units.map (ev y).toMonoidHom (x.base.link Fact.out o (port U i))) : ℂ)
    refine ((a y).power i).trans ?_
    refine Eq.trans ?_ (congrArg Units.val (x.base.link_map Fact.out (ev y).toRingHom o _)).symm
    congr 2
    exact (b y).symm
  let v : Slice.Choices x U := ⟨o,fun i => (u i).unit,g⟩
  refine ⟨ArrowPoint.ofChoices v,fun y => ArrowPoint.ext (e y) ?_⟩
  intro i
  rw [ArrowPoint.root_push,ArrowPoint.ofChoices_root]
  rfl

theorem continuous_of_roots (f : Y → (arrowChart T U r).C)
    (s : Continuous fun y => (source T U r).app (f y))
    (h : ∀ i, Continuous fun y => ((arrowPoints T U r ℂ (f y)).root i : ℂ)) :
    Continuous f := by
  obtain ⟨u,e⟩ := (continuous_pt _).mp s
  have g (y : Y) : (chartPoints T r _ u).push (ev y).toRingHom =
      (arrowPoints T U r ℂ (f y)).source := by
    rw [← chart_natural,e,source_points]
  obtain ⟨x,p⟩ := assemble (a := fun y => arrowPoints T U r ℂ (f y)) g h
  refine (continuous_pt _).mpr ⟨(arrowPoints T U r _).symm x,fun y => ?_⟩
  apply (arrowPoints T U r ℂ).injective
  rw [arrow_natural,Equiv.apply_symm_apply,p]

end LeanK6.Divisibility.RootAlgebra
end
