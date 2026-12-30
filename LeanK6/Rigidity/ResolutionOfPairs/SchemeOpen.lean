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

public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Hironaka.Scheme.Snc.Defs
public import LeanK6.Rigidity.ResolutionOfPairs.CompactOpen
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveCharts
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.GDelta.Basic

@[expose] public section

/-!
# Density through the first resolution and the compressed blowup

The pullback of the center is an effective Cartier divisor. Away from its
support the blowup is an isomorphism. In particular the inverse image of
any nonempty open disjoint from the center remains nonempty and dense.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {X : Scheme.{0}} [IrreducibleSpace X] (J : X.IdealSheafData)
    {V : X.Opens} (hV : (V : Set X).Nonempty) (hJ : ∀ y ∈ V, y ∉ J.support)

include hV hJ in
theorem irreducible_blowUp :
    IrreducibleSpace J.blowUp ∧
    ((J.blowUpπ ⁻¹ᵁ V : J.blowUp.Opens) : Set J.blowUp).Nonempty := by
  let U := J.support.compl
  have hiso : IsIso (J.blowUpπ ∣_ U) := blowUp.isIso_π_restrict_compl_support J
  obtain ⟨x,hx⟩ := hV
  have hxU : x ∈ U := hJ x hx
  constructor
  · apply irreducible_of_dense_restriction J.blowUpπ U ⟨x,hxU⟩
    have hd := dense_compl_invertible _ (blowUp.isInvertible_comap_π J)
    rw [support_comap] at hd
    exact hd
  · obtain ⟨z,hz⟩ := (J.blowUpπ ∣_ U).homeomorph.surjective ⟨x,hxU⟩
    have he : J.blowUpπ z.val = x :=
      (morphismRestrict_base_coe J.blowUpπ U z).symm.trans (congrArg Subtype.val hz)
    exact ⟨z.val, show J.blowUpπ z.val ∈ V from he.symm ▸ hx⟩

include hV hJ in
theorem nowhereDense_boundary_blowUp :
    IsNowhereDense (((J.blowUpπ ⁻¹ᵁ V : J.blowUp.Opens) : Set J.blowUp)ᶜ) := by
  obtain ⟨hirr,hne⟩ := irreducible_blowUp J hV hJ
  have ho := (J.blowUpπ ⁻¹ᵁ V).isOpen
  exact (isClosed_compl_and_isNowhereDense_compl.mpr ⟨ho, ho.dense hne⟩).2

end ResolutionCharts
end

/-!
# The open immersion into the resolved projective model

The isomorphism over the complement of the center lifts the original
open to the blowup. Properness follows by composition. The lifted open
is dense by irreducibility, and its complement has precisely the support
of the reduced normal-crossing boundary.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {X Y : Scheme.{0}} [IsIntegral Y] {k : Type} [Field k]

theorem open_into_resolved_model
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]
    (V : Y.Opens) (hV : (V : Set Y).Nonempty)
    (i : X ⟶ Y) [IsOpenImmersion i] (hi : Set.range i = (V : Set Y))
    (J : Y.IdealSheafData) (hJ : ∀ y ∈ V, y ∉ J.support)
    (E : J.blowUp.IdealSheafData) (m : ℕ)
    (hE : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V)
    [SmoothOfRelativeDimension m (J.blowUpπ ≫ π)] :
    IsProper (J.blowUpπ ≫ π) ∧ Smooth (J.blowUpπ ≫ π) ∧
      ∃ j : X ⟶ J.blowUp, IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ J.blowUpπ = i ∧ (E.support : Set J.blowUp) = (Set.range j)ᶜ := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsProper J.blowUpπ := blowUp.isProper_π J
  have : IsIso (J.blowUpπ ∣_ J.support.compl) := blowUp.isIso_π_restrict_compl_support J
  obtain ⟨j,ho,hj,hr⟩ := lift_open_of_restrict_iso J.blowUpπ J.support.compl i
    (by rw [hi]; exact fun {y} hy => hJ y hy)
  rw [hi] at hr
  refine ⟨inferInstance, SmoothOfRelativeDimension.smooth m _, j, ho, ?_, hj, ?_⟩
  · obtain ⟨hirr,hne⟩ := irreducible_blowUp J hV hJ
    change Dense (Set.range j)
    rw [hr]
    exact (J.blowUpπ ⁻¹ᵁ V).isOpen.dense hne
  · rw [hr]
    exact Set.ext hE

end ResolutionCharts
end
