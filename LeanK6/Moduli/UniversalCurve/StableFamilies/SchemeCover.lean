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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.HomSheaf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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


open AlgebraicGeometry

variable {A B : SchemeOver}

theorem factor_open (i : A ⟶ B) [IsOpenImmersion i.left] (u : space X ⟶ B)
    (h : Set.range u.left ⊆ Set.range i.left) :
    ∃ v : space X ⟶ A, v ≫ i = u := by
  let v := IsOpenImmersion.lift i.left u.left h
  have a : v ≫ i.left = u.left := IsOpenImmersion.lift_fac _ _ _
  have e : v ≫ A.hom = (space X).hom := by
    rw [← Over.w i,← Category.assoc,a,Over.w]
  exact ⟨Over.homMk v e,over_ext a⟩

theorem neighborhood {U : Set (space X).left} (hu : IsOpen U)
    (p : Ideal X.unop) (hp : p.IsPrime) (h : (⟨p,hp⟩ : PrimeSpectrum X.unop) ∈ U) :
    ∃ (Y : Site) (f : Y ⟶ X), Set.range (send f).left ⊆ U ∧ f.unop.hom.toRingHom.Etale ∧
      ∃ q : Ideal Y.unop, q.IsPrime ∧ q.comap f.unop.hom.toRingHom = p := by
  obtain ⟨_,⟨a,rfl⟩,ha,l⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hu
  obtain ⟨B,_,_,φ,k,e,q,hq,hφ⟩ := Gather.basic_open (R:=X.unop) a p hp ha
  refine ⟨op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom φ).op,?_,e,q,hq,hφ⟩
  rintro x ⟨y,rfl⟩
  apply l
  exact fun hy => (PrimeSpectrum.isPrime y).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hy k)

namespace Atlas
variable (P : Atlas F)

def charts (u : space X ⟶ P.scheme) : Sieve X where
  arrows := fun {Y} f => ∃ (i : P.I) (a : Y ⟶ P.U i), send f ≫ u = send a ≫ P.into i
  downward_closed := by
    rintro Y Z f ⟨i,a,h⟩ g
    exact ⟨i,g ≫ a,by rw [send_comp,send_comp,Category.assoc,Category.assoc,h]⟩

theorem covers (u : space X ⟶ P.scheme) : P.charts u ∈ etaleTopology X := by
  apply covers_etale
  intro p hp
  obtain ⟨i,y,e⟩ := P.jointly (u.left (⟨p,hp⟩ : PrimeSpectrum X.unop))
  let U := u.left ⁻¹' Set.range (P.into i).left
  have h : IsOpen U := (P.into i).left.isOpenMap.isOpen_range.preimage u.left.continuous
  obtain ⟨Y,f,hf,et,q,hq,l⟩ := neighborhood (X:=X) h p hp ⟨y,e⟩
  obtain ⟨v,hv⟩ := factor_open (P.into i) (send f ≫ u) (by
    rintro _ ⟨z,rfl⟩
    exact hf ⟨z,rfl⟩)
  obtain ⟨g,rfl⟩ := send_surjective v
  exact ⟨Y,f,⟨i,g,hv.symm⟩,et,q,hq,l⟩

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
