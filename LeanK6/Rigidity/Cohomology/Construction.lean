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

public import LeanK6.Rigidity.Cohomology.Start
public import LeanK6.Rigidity.Cohomology.Comparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Iterated unshifted Deligne construction by cochain complexes. At each stage one can
choose an arbitrary nonnegative injective representative, push it forward and truncate
below the codimension of the new stratum. Changes of representative by
quasi-isomorphisms are allowed in either direction. The finite-monodromy calculation
gives a comparison from the single complex of the ordinary direct image at every stage
and for every sequence of choices.
-/

noncomputable section

open CategoryTheory HomologicalComplex

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 110000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 4800

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ}

abbrev smartImage (A : Boundary j d) (n : ℕ) (I : CochainComplex (Sh ↥(A.stage n)) ℕ) :
    CochainComplex (Sh ↥(A.stage (n+1))) ℕ :=
  HomologicalComplex.truncLE
    (((Derived.push (A.nextStage n)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I) (below (n+1))

/-- Nonnegative representatives of the unshifted Deligne extension.
The input is the local system transported to the open stratum. -/
inductive Constructed (A : Boundary j d) (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L) :
    (n : ℕ) → CochainComplex (Sh ↥(A.stage n)) ℕ → Prop
  | initial : Constructed A D 0 ((CochainComplex.single₀ _).obj (A.initialSheaf D))
  | forward {n : ℕ} {K L : CochainComplex (Sh ↥(A.stage n)) ℕ}
      (h : Constructed A D n K) (f : K ⟶ L) (q : QuasiIso f) : Constructed A D n L
  | backward {n : ℕ} {K L : CochainComplex (Sh ↥(A.stage n)) ℕ}
      (h : Constructed A D n K) (f : L ⟶ K) (q : QuasiIso f) : Constructed A D n L
  | extend {n : ℕ} {I : CochainComplex (Sh ↥(A.stage n)) ℕ}
      (hn : n < d) (h : Constructed A D n I) (inj : ∀ i, Injective (I.X i)) :
      Constructed A D (n+1) (A.smartImage n I)

variable (A : Boundary j d) (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L)

theorem initialComparison :
    ∃ f : (CochainComplex.single₀ _).obj (A.onStage D 0) ⟶
        (CochainComplex.single₀ _).obj (A.initialSheaf D), QuasiIso f := by
  have := A.initialMap_iso D
  exact ⟨(CochainComplex.single₀ _).map (A.initialMap D), by infer_instance⟩

theorem extensionComparison (h : A.IsMiddle D) (n : ℕ)
    (I : InjectiveResolution (A.onStage D n)) :
    ∃ f : (CochainComplex.single₀ _).obj (A.onStage D (n+1)) ⟶
      A.smartImage n I.cocomplex, QuasiIso f :=
  comparison_truncated _ _ (Nat.succ_pos n) (A.stage_quasiIso D h n I)

/-- Independence of all the choices of representatives and resolutions. -/
theorem constructed_comparison (h : A.IsMiddle D) {n : ℕ}
    {K : CochainComplex (Sh ↥(A.stage n)) ℕ} (a : A.Constructed D n K) :
    ∃ f : (CochainComplex.single₀ _).obj (A.onStage D n) ⟶ K, QuasiIso f := by
  induction a with
  | initial => exact A.initialComparison D
  | forward _ f q ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g ≫ f, by infer_instance⟩
  | backward _ f q ih =>
    obtain ⟨g, hg⟩ := ih
    exact backward_single f g
  | @extend n I _ _ inj ih =>
    obtain ⟨g, hg⟩ := ih
    let R : InjectiveResolution (A.onStage D n) :=
      { cocomplex := I, injective := inj, ι := g, quasiIso := hg }
    exact A.extensionComparison D h n R

/-- The extension exists through all strata. The chosen representatives
may be the restrictions of the ordinary direct image in degree zero. -/
theorem constructed_single (h : A.IsMiddle D) (n : ℕ) (hn : n ≤ d) :
    A.Constructed D n ((CochainComplex.single₀ _).obj (A.onStage D n)) := by
  induction n with
  | zero =>
    obtain ⟨f, q⟩ := A.initialComparison D
    exact .backward .initial f q
  | succ n ih =>
    let I := InjectiveResolution.of (A.onStage D n)
    obtain ⟨f, q⟩ := A.extensionComparison D h n I
    have a : A.Constructed D n I.cocomplex :=
      .forward (ih (Nat.le_of_succ_le hn)) I.ι I.quasiIso
    exact .backward (.extend hn a I.injective) f q

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
