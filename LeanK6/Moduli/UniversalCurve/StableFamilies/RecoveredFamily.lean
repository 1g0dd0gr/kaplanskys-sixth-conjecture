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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.FamilyAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Comparison

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : R.Recognized) (u : space X ⟶ B)

def domains : Sieve X where
  arrows := fun {_} f => ∃ (T : Tree m) (q : Windows.Slot T),
    Set.range (send f ≫ u).left ⊆ R.region hm q h
  downward_closed := by
    rintro Y Z f ⟨T,q,hf⟩ g
    refine ⟨T,q,?_⟩
    rw [send_comp,Category.assoc]
    rintro _ ⟨z,rfl⟩
    exact hf ⟨(send g).left z,rfl⟩

theorem covers : R.domains hm h u ∈ etaleTopology X := by
  apply covers_etale
  intro I hI
  obtain ⟨T,q,k⟩ := R.region_cover hm h (u.left (⟨I,hI⟩ : PrimeSpectrum X.unop))
  obtain ⟨Y,f,l,e,J,hJ,r⟩ := neighborhood (X:=X)
    ((R.region_open hm q h).preimage u.left.continuous) I hI k
  refine ⟨Y,f,⟨T,q,?_⟩,e,J,hJ,r⟩
  rintro _ ⟨y,rfl⟩
  exact l ⟨y,rfl⟩

theorem local_coordinates (f : Y ⟶ X) (k : R.domains hm h u f) :
    ∃ d : Data m Y.unop, global (S:=Y) d = pull f (R.base u) := by
  obtain ⟨T,q,r⟩ := k
  have := base_open T
  have l : Set.range ((send f ≫ u) ≫ R.classifier hm).left ⊆ Set.range (baseChart T).left := by
    rintro _ ⟨y,rfl⟩
    exact Window.projected_sub hm q ((R.region_iff hm q h _).mp (r ⟨y,rfl⟩))
  obtain ⟨v,e⟩ := factor_open (baseChart T) _ l
  obtain ⟨a,rfl⟩ := send_surjective v
  refine ⟨(raw T).push a.unop.hom.toRingHom,?_⟩
  change entry T a = _
  rw [← classify_baseChart hm,e,R.base_test,R.base_pull]

def family : Family m X where
  domain := R.domains hm h u
  cover := R.covers hm h u
  data f k := (R.local_coordinates hm h u f k).choose
  change := by
    intro Y Z f k g
    apply global_iff (S:=Z) |>.mp
    rw [← pull_global,(R.local_coordinates hm h u f k).choose_spec,pull_comp]
    exact (R.local_coordinates hm h u (g ≫ f)
      ((R.domains hm h u).downward_closed k g)).choose_spec.symm

theorem family_value : (R.family hm h u).value = R.base u := by
  apply Ratios.separated (R.family hm h u).cover
  intro Y f k
  rw [Family.local_value _ _ k]
  exact (R.local_coordinates hm h u f k).choose_spec

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
