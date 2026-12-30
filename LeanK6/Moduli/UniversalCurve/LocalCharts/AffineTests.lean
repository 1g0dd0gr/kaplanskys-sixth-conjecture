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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Flat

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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

def asSite {R : CommRingCat} (u : Spec R ⟶ A.left) : Site :=
  let := (show ℂ →+* R from (Spec.preimage (u ≫ A.hom)).hom).toAlgebra
  spec R

def overSite {R : CommRingCat} (u : Spec R ⟶ A.left) : space (asSite (A:=A) u) ⟶ A :=
  Over.homMk u (Spec.map_preimage _).symm

theorem affine_test {V W : Scheme.{0}} {f g : V ⟶ W}
    (h : ∀ (R : CommRingCat) (u : Spec R ⟶ V), u ≫ f = u ≫ g) :
    f = g :=
  V.affineCover.hom_ext _ _ fun i => h (V.affineOpenCover.X i) (V.affineOpenCover.f i)

theorem over_test {f g : A ⟶ B}
    (h : ∀ {X : Site} (u : space X ⟶ A), u ≫ f = u ≫ g) : f = g := by
  apply over_ext
  apply affine_test
  intro R u
  exact congrArg (fun v : space (asSite (A:=A) u) ⟶ B => v.left) (h (overSite (A:=A) u))

theorem mono_from_test (a : A ⟶ B)
    (h : ∀ {X : Site} (u v : space X ⟶ A), u ≫ a = v ≫ a → u = v) :
    Mono a.left := by
  constructor
  intro W b c e
  apply affine_test
  intro R x
  let T := asSite (A:=A) (x ≫ b)
  let u : space T ⟶ A := overSite (x ≫ b)
  let v : space T ⟶ A := Over.homMk (x ≫ c) (by
    have r : (x ≫ c) ≫ a.left = (x ≫ b) ≫ a.left := by rw [Category.assoc,Category.assoc,e]
    rw [← Over.w a,← Category.assoc,r,Category.assoc,Over.w]
    exact Over.w u)
  have l : u ≫ a = v ≫ a := by
    apply over_ext
    change (x ≫ b) ≫ a.left = (x ≫ c) ≫ a.left
    rw [Category.assoc,Category.assoc,e]
  exact congrArg (fun t : space T ⟶ A => t.left) (h u v l)

namespace AffineCover

abbrev I (A : SchemeOver) := A.left.affineOpenCover.I₀

def patch (A : SchemeOver) (i : I A) : Site :=
  asSite (A:=A) (A.left.affineOpenCover.f i)

def chart (A : SchemeOver) (i : I A) : space (patch A i) ⟶ A :=
  overSite (A.left.affineOpenCover.f i)

instance open_chart (A : SchemeOver) (i : I A) : IsOpenImmersion (chart A i).left :=
  inferInstanceAs (IsOpenImmersion (A.left.affineCover.f i))

def sieve (u : space X ⟶ A) : Sieve X where
  arrows := fun {Y} f => ∃ (i : I A) (a : Y ⟶ patch A i), send f ≫ u = send a ≫ chart A i
  downward_closed := by
    rintro Y Z f ⟨i,a,h⟩ g
    exact ⟨i,g ≫ a,by rw [send_comp,send_comp,Category.assoc,Category.assoc,h]⟩

theorem covers (u : space X ⟶ A) : sieve u ∈ etaleTopology X := by
  apply covers_etale
  intro p hp
  obtain ⟨i,y,e⟩ := A.left.affineCover.exists_eq (u.left (⟨p,hp⟩ : PrimeSpectrum X.unop))
  let U := u.left ⁻¹' Set.range (chart A i).left
  have h : IsOpen U := (chart A i).left.isOpenMap.isOpen_range.preimage u.left.continuous
  obtain ⟨Y,f,hf,et,q,hq,l⟩ := neighborhood (X:=X) h p hp ⟨y,e⟩
  obtain ⟨v,hv⟩ := factor_open (chart A i) (send f ≫ u) (by
    rintro _ ⟨z,rfl⟩
    exact hf ⟨z,rfl⟩)
  obtain ⟨g,rfl⟩ := send_surjective v
  exact ⟨Y,f,⟨i,g,hv.symm⟩,et,q,hq,l⟩

end AffineCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
