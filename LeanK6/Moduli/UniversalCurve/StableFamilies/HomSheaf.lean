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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Scheme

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

local notation "C₀" => CommRingCat.of ℂ
local notation "B₀" => Spec C₀
local notation "Ψ" => algSpec C₀
local notation "Φ" => (Ψ) ⋙ Over.forget B₀


local instance : (Ψ).Full := algSpec.instFull (R:=C₀)
local instance : (Ψ).Faithful := algSpec.instFaithful (R:=C₀)

local notation "K₀" => Scheme.fppfTopology.over (B₀)

local instance : PreservesLimitsOfShape WalkingCospan (Ψ) :=
  (preservesLimitsOfSize_algSpec.{0,0} (R:=C₀)).preservesLimitsOfShape

def homs (A : SchemeOver) : Siteᵒᵖ ⥤ Type := (Ψ).op ⋙ yoneda.obj A

theorem homs_sheaf (A : SchemeOver) : Presieve.IsSheaf etaleTopology (homs A) := by
  have h : etaleTopology ≤ (Ψ).restrictedTopology (K₀) :=
    (etale_le_iff _).mpr fun _ _ c =>
      Functor.mem_restrictedTopology_of_functorPushforward_mem (etale_family_pushforward c)
  let J := (K₀).toPrecoverage.toGrothendieck
  have : J.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le (K₀).toGrothendieck_toPrecoverage_le
  have : (Ψ).IsContinuous ((Ψ).restrictedTopology (K₀)) J :=
    Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
      (Ψ) ((K₀).toPrecoverage.comap (Ψ)) (K₀).toPrecoverage le_rfl
  exact Presieve.isSheaf_of_le (homs A) h ((Ψ).op_comp_isSheaf_of_types _ J (J.yoneda.obj A))

variable {A B : SchemeOver} {D : Sieve X}

theorem separated (q : D ∈ etaleTopology X) {a b : space X ⟶ A}
    (e : ∀ {Y : Site} (f : Y ⟶ X), D f → send f ≫ a = send f ≫ b) : a = b := by
  apply (homs_sheaf A _ q).isSeparatedFor.ext
  intro Y f hf
  exact e f hf

theorem descend (q : D ∈ etaleTopology X)
    (a : ∀ {Y : Site} (f : Y ⟶ X), D f → (space Y ⟶ A))
    (e : ∀ {Y Z : Site} (f : Y ⟶ X) (hf : D f) (g : Z ⟶ Y),
      send g ≫ a f hf = a (g ≫ f) (D.downward_closed hf g)) :
    ∃ b : space X ⟶ A, ∀ {Y : Site} (f : Y ⟶ X) (hf : D f), send f ≫ b = a f hf := by
  let k : Presieve.FamilyOfElements (homs A) D.arrows := fun _ f h => a f h
  have l : k.Compatible := by
    intro Y Z W f g u v hu hv t
    change send f ≫ a u hu = send g ≫ a v hv
    rw [e,e]
    congr 1
  exact ⟨(homs_sheaf A _ q).amalgamate k l,fun _ _ => (homs_sheaf A _ q).valid_glue l _ _⟩

theorem send_surjective : Function.Surjective (send (X:=X) (Y:=Y)) := by
  intro f
  exact ⟨(Ψ).preimage f,(Ψ).map_preimage f⟩

theorem send_injective_left {f g : X ⟶ Y} (e : (send f).left = (send g).left) : f = g :=
  send_injective (over_ext e)

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
