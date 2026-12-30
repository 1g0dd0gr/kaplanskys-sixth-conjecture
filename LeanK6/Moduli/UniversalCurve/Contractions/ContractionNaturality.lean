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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCompatibility
public import LeanK6.Moduli.UniversalCurve.Deformations.CompareMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

variable {A' B' : SchemeOver} {p' : A' ⟶ B'} {s' : Option (Fin m) → (B' ⟶ A')}
variable {C : Geometric p s} {C' : Geometric p' s'} {a : A ⟶ A'} {b : B ⟶ B'}

namespace Geometric

def CommonRefinement (C : Geometric p s) (C' : Geometric p' s') (a : A ⟶ A') : Prop :=
  ∀ {X Y Z : Site} (L : Presentation p s X) (H : Presentation p' s' Y)
    (t : L.Point) (u : H.Point) (f : Z ⟶ X) (g : Z ⟶ Y),
    C.allowed L → C'.allowed H →
    (send f ≫ L.projection t) ≫ a = send g ≫ H.projection u →
    ∃ P : Sieve Z, P ∈ etaleTopology Z ∧
      ∀ {T : Site} (k : T ⟶ Z), P k →
        Patch.Common (P:=L.atPoint t) (Q:=H.atPoint u) L.pole H.pole
          (k ≫ f).unop.hom.toRingHom (k ≫ g).unop.hom.toRingHom

namespace CommonRefinement

theorem compatible (h : C.CommonRefinement C' a) : C.system.Compatible C'.system a := by
  intro X u D x y t w hx hy
  obtain ⟨Y,L,f,v,i,hL,hl,rfl,rfl⟩ := hx
  obtain ⟨Z,H,g,z,j,hH,hh,rfl,rfl⟩ := hy
  obtain ⟨P,hP,e⟩ := h L H v z f g hL hH (by rw [hl,hh])
  intro r s t
  apply Frame.Transport.unique_scalar hP
  intro W k hk
  exact t k.unop.hom.toRingHom ((e k hk).linked i j)

theorem classifier (h : C.CommonRefinement C' a) (hm : 2 ≤ m)
    (e : s none ≫ a = b ≫ s' none) :
    C.comparison.classifier hm = b ≫ C'.comparison.classifier hm := by
  apply Models.over_test
  intro X u
  apply (Models.classify hm X).injective
  rw [← Category.assoc u b,C.comparison.base_test,C'.comparison.base_test]
  exact System.Compatible.base (C:=C.system) (C':=C'.system) h.compatible e u

theorem universal (h : C.CommonRefinement C' a) (hm : 2 ≤ m) :
    C.comparison.universal hm = a ≫ C'.comparison.universal hm := by
  apply Models.over_test
  intro X u
  apply (Models.sections hm X).injective
  rw [← Category.assoc u a,C.comparison.moving_test,C'.comparison.moving_test]
  exact System.Compatible.moving (C:=C.system) (C':=C'.system) h.compatible u

end CommonRefinement

end Geometric

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
