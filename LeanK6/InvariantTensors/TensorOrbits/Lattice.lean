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

public import LeanK6.InvariantTensors.TensorOrbits.Mixed
public import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Integral lattice bases over a finite extension of the original field -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module

variable {I J : Type*} (d : I → ℕ) (s t : J → List I) {K L : Type*} [Field K] [Field L]

theorem gauge_of_map (ι : K →+* L) (g : GaugeIndex d → K)
    (hg : IsGauge d (ι ∘ g)) : IsGauge d g := by
  intro i b
  have h : ι.mapMatrix (matrixAt d g i b * matrixAt d g i (!b)) = ι.mapMatrix 1 := by
    rw [map_mul,map_one]
    exact hg i b
  exact Matrix.ext fun u v => ι.injective (congrArg (fun M => M u v) h)

theorem map_inBasis (ι : K →+* L) (a : Coefficient d s t → K) {g : GaugeIndex d → K}
    (hg : IsGauge d g) (x : Coefficient d s t) :
    ι (inBasis d s t a (latticeBasis d hg) x) =
      transformed d s t (ι ∘ a) (ι ∘ g) x := by
  rw [inBasis_eq]
  exact congrFun (Split.mixed_field d s t ι a g) x

/-- The span over the valuation ring is free on precisely the displayed
basis and spans the whole space after extending scalars. -/
def IsFull {V : Type*} [AddCommGroup V] [Module L V]
    (O : ValuationSubring L) [Module O V] [IsScalarTower O L V]
    (b : Basis I L V) : Prop :=
  let Λ := Submodule.span O (Set.range b)
  (∃ B : Basis I O Λ, ∀ i, (B i : V) = b i) ∧
    Submodule.span L (Λ : Set V) = ⊤

theorem span_full {V : Type*} [AddCommGroup V] [Module L V]
    (O : ValuationSubring L) [Module O V] [IsScalarTower O L V]
    (b : Basis I L V) : IsFull O b := by
  refine ⟨⟨b.restrictScalars O,fun i => b.restrictScalars_apply O i⟩,?_⟩
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_mono (fun _ hx => Submodule.subset_span hx)

variable [Finite I] {p : ℕ} [Fact p.Prime] [Algebra K (PadicAlgCl p)]
    [Algebra.IsAlgebraic K (PadicAlgCl p)]

/-- Adjoin the finitely many matrix and inverse entries. The pullback
of the coordinate lattice is the span of the columns of the inverse. -/
theorem finite_extension_of_gauge (a : Coefficient d s t → K) (g : GaugeIndex d → PadicAlgCl p)
    (hg : IsGauge d g)
    (hi : ∀ i, transformed d s t (algebraMap K (PadicAlgCl p) ∘ a) g i ∈ integers p) :
    ∃ E : IntermediateField K (PadicAlgCl p), FiniteDimensional K E ∧
      ∃ b : ∀ i, Basis (Fin (d i)) E (Fin (d i) → E),
        (∀ i, IsFull ((integers p).comap E.val.toRingHom) (b i)) ∧
        ∀ x, inBasis d s t (algebraMap K E ∘ a) b x ∈ (integers p).comap E.val.toRingHom := by
  obtain ⟨E,hE,w,hw⟩ := finite_coordinates K g
  have hw' : E.val.toRingHom ∘ w = g := hw
  have hu : IsGauge d w := gauge_of_map d E.val.toRingHom w (hw'.symm ▸ hg)
  refine ⟨E,hE,latticeBasis d hu,fun i => span_full _ _,fun x => ?_⟩
  rw [ValuationSubring.mem_comap,map_inBasis,hw']
  have ha : E.val.toRingHom ∘ (algebraMap K E ∘ a) = algebraMap K (PadicAlgCl p) ∘ a :=
    funext fun i => E.val.commutes _
  rw [ha]
  exact hi x

end LeanK6.IntegralTensors.Orbit
