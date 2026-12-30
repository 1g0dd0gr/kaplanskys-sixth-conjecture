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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Subcanonical
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option synthInstance.maxSize 11000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "C₀" => CommRingCat.of ℂ
local notation "F₀" => algSpec C₀
local notation "F" => (F₀) ⋙ Over.forget (Spec C₀)

def schemeEtale {C : Type 1} [Category.{0} C] [HasPullbacks C] (G : C ⥤ Scheme.{0})
    [PreservesLimitsOfShape WalkingCospan G] : GrothendieckTopology C where
  sieves S := {R | ∀ x : G.obj S, ∃ (T : C) (f : T ⟶ S),
    R f ∧ AlgebraicGeometry.Etale (G.map f) ∧ ∃ y : G.obj T, G.map f y = x}
  top_mem' S x := by
    refine ⟨S, 𝟙 _, trivial, ?_, x, ?_⟩
    · rw [G.map_id]
      infer_instance
    · rw [G.map_id]
      rfl
  pullback_stable' {X Y R} f h y := by
    obtain ⟨T,g,hg,eg,t,ht⟩ := h (G.map f y)
    have pb := (IsPullback.of_hasPullback g f).map G
    obtain ⟨w,_,e⟩ := Scheme.exists_preimage_of_isPullback pb t y ht
    refine ⟨pullback g f, pullback.snd g f, ?_,
      MorphismProperty.of_isPullback (P:=@AlgebraicGeometry.Etale) pb eg, w, e⟩
    change R (pullback.snd g f ≫ f)
    rw [← pullback.condition]
    exact R.downward_closed hg _
  transitive' {X S} h R k x := by
    obtain ⟨Y,f,hf,ef,y,hy⟩ := h x
    obtain ⟨T,g,hg,eg,t,ht⟩ := k hf y
    refine ⟨T, g ≫ f, hg, ?_, t, ?_⟩
    · rw [G.map_comp]
      infer_instance
    · rw [G.map_comp, Scheme.Hom.comp_apply, ht, hy]

local instance : PreservesLimitsOfShape WalkingCospan (F₀) :=
  (preservesLimitsOfSize_algSpec.{0,0} (R:=C₀)).preservesLimitsOfShape

theorem jointly_iff_scheme {S : Site} (R : Sieve S) :
    JointlyEtale R ↔ R ∈ schemeEtale (F) S := by
  constructor
  · intro h x
    obtain ⟨T,f,r,e,q,hq,u⟩ := h (PrimeSpectrum.asIdeal x) (PrimeSpectrum.isPrime x)
    exact ⟨T,f,r,(HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)
          (φ:=((commAlgCatEquivUnder C₀).functor.map f.unop).right)).mpr e, ⟨q,hq⟩, PrimeSpectrum.ext u⟩
  · intro h m hm
    obtain ⟨T,f,r,e,q,hq⟩ := h ⟨m,hm⟩
    exact ⟨T,f,r,(HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)
          (φ:=((commAlgCatEquivUnder C₀).functor.map f.unop).right)).mp e,
          PrimeSpectrum.asIdeal q,PrimeSpectrum.isPrime q,congrArg PrimeSpectrum.asIdeal hq⟩

theorem jointly_of_mem {S : Site} {R : Sieve S} (h : R ∈ etaleTopology S) : JointlyEtale R :=
  (jointly_iff_scheme R).mpr (((etale_le_iff (schemeEtale (F))).mpr
    (fun _ Q j => (jointly_iff_scheme Q).mp j)) S h)

theorem finite_cover {S : Site} {R : Sieve S} (h : R ∈ etaleTopology S) :
    ∃ (ι : Type) (_ : Finite ι) (T : ι → Site) (f : ∀ i, T i ⟶ S),
      (∀ i, R (f i)) ∧ (∀ i, (f i).unop.hom.toRingHom.Etale) ∧
      ∀ m : Ideal S.unop, m.IsPrime → ∃ i, ∃ q : Ideal (T i).unop,
        q.IsPrime ∧ q.comap (f i).unop.hom.toRingHom = m := by
  let I := PrimeSpectrum S.unop
  choose T f hf et cov using fun x : I => jointly_of_mem h x.asIdeal x.isPrime
  let U : I → Set I := fun x => Set.range (PrimeSpectrum.comap (f x).unop.hom.toRingHom)
  have H : ∀ x, IsOpen (U x) := by
    intro x
    let g := (F).map (f x)
    have : AlgebraicGeometry.Etale g :=
      (HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)
        (φ:=((commAlgCatEquivUnder C₀).functor.map (f x).unop).right)).mpr (et x)
    exact g.isOpenMap.isOpen_range
  have H' : Set.univ ⊆ ⋃ x, U x := by
    intro y _
    obtain ⟨q,hq,e⟩ := cov y
    exact Set.mem_iUnion.mpr ⟨y, ⟨q,hq⟩, PrimeSpectrum.ext e⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U H H'
  refine ⟨↥t,inferInstance,fun i => T i,fun i => f i,fun i => hf i,fun i => et i,?_⟩
  intro m hm
  obtain ⟨i,h'⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ (⟨m,hm⟩ : I)))
  obtain ⟨hi,q,hq⟩ := Set.mem_iUnion.mp h'
  exact ⟨⟨i,hi⟩,q.asIdeal,q.isPrime,congrArg PrimeSpectrum.asIdeal hq⟩

end LeanK6.Divisibility.Algebraic.Fibered
end
