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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedPairRing
public import LeanK6.Moduli.UniversalCurve.StableFamilies.OnStalks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Models
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem ClosedPair.restrict {X Y U : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine U]
    (k : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) (i : U ⟶ X) (f : U ⟶ Y)
    (h : k ≫ i.appTop = f.appTop) :
    i ≫ X.isoSpec.hom ≫ Spec.map k ≫ Y.isoSpec.inv = f := by
  rw [← Scheme.isoSpec_hom_naturality_assoc,← Spec.map_comp_assoc,h,
    Scheme.isoSpec_inv_naturality,Iso.hom_inv_id_assoc]

theorem closedPair {X Y U V : Scheme.{0}} [IsAffine X] [IsAffine Y]
    [AlgebraicGeometry.IsReduced X] (i : U ⟶ X) (j : V ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] (f : U ⟶ Y) (g : V ⟶ Y)
    (cover : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range j)
    (e : pullback.fst i j ≫ f = pullback.snd i j ≫ g) :
    ∃ k : X ⟶ Y, i ≫ k = f ∧ j ≫ k = g := by
  obtain ⟨hu,hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  obtain ⟨hv,hj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine j
  have agree (u v : Γ(X, ⊤)) (l : i.appTop u = i.appTop v)
      (r : j.appTop u = j.appTop v) : u = v := by
    apply Retraction.eq_by_pieces
    intro x _
    rcases cover x with h|h
    · exact ⟨U,i,h,l⟩
    exact ⟨V,j,h,r⟩
  have sq := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback i j)
  have eq : f.appTop ≫ (pullback.fst i j).appTop = g.appTop ≫ (pullback.snd i j).appTop := by
    rw [← Scheme.Hom.comp_appTop,e,Scheme.Hom.comp_appTop]
  obtain ⟨k,l,r⟩ := ClosedPair.glue sq hi hj agree _ _ eq
  exact ⟨X.isoSpec.hom ≫ Spec.map k ≫ Y.isoSpec.inv,
    ClosedPair.restrict k i f l,ClosedPair.restrict k j g r⟩

end LeanK6.Divisibility.RootAlgebra.Ratios.Models
end
