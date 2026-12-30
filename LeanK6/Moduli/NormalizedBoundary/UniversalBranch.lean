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

public import LeanK6.Moduli.NormalizedBoundary.UniversalGeneric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r] {S T : Site} {W : Ambient m r S}

def Dominates (W : Ambient m r S) (D : Cut m) : Prop :=
  ∃ (T : Site) (f : T ⟶ S), Function.Injective f.unop.hom ∧
    ∃ P : Presentation (W.restrict f), RingHom.ker P.chart.point.unop.hom.toRingHom =
      Slice.seamIdeal (tree P.chart.index) r D

theorem chart_iff (P : Presentation W) (D : Cut m) :
    Vanishes D W ↔ Slice.cutParameter (tree P.chart.index) r D ∈
      RingHom.ker P.chart.point.unop.hom.toRingHom := by
  have a : Vanishes D W ↔ Vanishes D (Section.single (A:=roots m r) P.chart) :=
    ⟨fun h => Vanishes.change h (inv P.arrow),fun h => Vanishes.change h P.arrow⟩
  rw [a,vanishes_iff,onCut_equations,Equations.single P.chart]
  refine (Components.oneAt_mul_iff D (fun E => (read P.chart).sectionVal (.inr E))).trans ?_
  have k := Slice.evaluate_section D (read P.chart)
  rw [read_eval] at k
  change (read P.chart).sectionVal (.inr D) = 0 ↔ P.chart.point.unop.hom
    ((Slice.universal (tree P.chart.index) r).sectionVal (.inr D)) = 0
  exact ⟨fun u => k.trans u,fun v => k.symm.trans v⟩

theorem regular_ne {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] (f : A →+* B)
    {J : Ideal A} (k : RingHom.ker f = J) {a : A}
    (h : Ideal.Quotient.mk J a ∈ nonZeroDivisors (A ⧸ J)) : a ∉ J := by
  intro ha
  have v : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have z : (1 : A ⧸ J) = 0 :=
    mem_nonZeroDivisors_iff_left.mp h _ ((mul_one _).trans v)
  have top : (1 : A) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ((map_one _).trans z)
  have e : f 1 = 0 := show _ ∈ RingHom.ker f from k.symm ▸ top
  exact one_ne_zero ((map_one _).symm.trans e)

theorem Dominates.unique [IsDomain S.unop] {D : Cut m} (h : Dominates W D) :
    UniqueGenericBranch W := by
  obtain ⟨T,f,hf,P,k⟩ := h
  have v (E : Cut m) : Vanishes E (W.restrict (genericMap S)) ↔
      Slice.cutParameter (tree P.chart.index) r E ∈ Slice.seamIdeal (tree P.chart.index) r D := by
    rw [generic_iff,← k,← chart_iff]
    exact ⟨fun h => h.pull f,Vanishes.reflect f hf⟩
  refine ⟨D,(v D).mpr (Slice.cut_zero _ _ _),fun E hE => ?_⟩
  by_contra hn
  let : Nontrivial T.unop := hf.nontrivial
  exact regular_ne P.chart.point.unop.hom.toRingHom k
    (Slice.seam_separate (tree P.chart.index) r D E (Ne.symm hn)) ((v E).mp hE)

variable [IsDomain S.unop]

theorem affine_generic_iff (D : Cut m) (W : Ambient m r S) :
    Vanishes D (W.restrict (genericMap S)) ↔ ∀ {T : Site} (f : T ⟶ S)
      (P : Presentation (W.restrict f)), AffineBranch D P.chart := by
  rw [generic_iff,vanishes_iff,← fixed_iff,fixed_affine_iff]

theorem UniqueGenericBranch.unique_iso (h : UniqueGenericBranch W) (X Y : Above W) :
    ∃! _ : X ≅ Y, True := by
  let E := genericFiber W
  have t (p : GenericLabels W) : p.val = h.choose := h.choose_spec.2 p.val p.property
  have e : E.functor.obj X = E.functor.obj Y :=
    Discrete.ext (Subtype.ext ((t _).trans (t _).symm))
  exact ⟨E.functor.preimageIso (eqToIso e),trivial,fun _ _ => Iso.ext (Above.ext _ _)⟩

theorem UniqueGenericBranch.lift (h : UniqueGenericBranch W) :
    ∃ X : Above W, ∀ Y : Above W, ∃! _ : Y ≅ X, True :=
  ⟨Above.strict ((generic_unique_iff W).mp h).choose,fun _ => h.unique_iso _ _⟩

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
