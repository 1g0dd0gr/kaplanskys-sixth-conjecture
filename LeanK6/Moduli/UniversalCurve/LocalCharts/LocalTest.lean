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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineTests
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

open AlgebraicGeometry

theorem from_stalks {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have t (x : X) : f x = g x := by
    simpa using congrArg (fun a : Spec (X.presheaf.stalk x) ⟶ Y =>
      a (IsLocalRing.closedPoint (X.presheaf.stalk x))) (h x)
  have k (x : X) : f.stalkMap x =
      Y.presheaf.stalkSpecializes (Inseparable.of_eq (t x).symm).specializes ≫ g.stalkMap x := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk _)]
    simpa [Scheme.SpecMap_stalkSpecializes_fromSpecStalk] using h x
  have e : f.base = g.base := by
    ext x
    exact t x
  refine Scheme.Hom.ext e ?_
  intro U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  have hx' : f x ∈ U := (t x).symm ▸ (show g x ∈ U from hx)
  have l : f.app U ≫ X.presheaf.germ _ x hx' = g.app U ≫ X.presheaf.germ _ x hx := by
    rw [← Scheme.Hom.germ_stalkMap f U x hx',k,
      TopCat.Presheaf.germ_stalkSpecializes_assoc,Scheme.Hom.germ_stalkMap]
  have r := X.presheaf.germ_res_apply (eqToHom congr((TopologicalSpace.Opens.map $e.symm).obj U))
    x hx (f.app U s)
  exact r.trans (congrArg (fun a : Γ(Y,U) ⟶ X.presheaf.stalk x => a s) l)

theorem local_test {A B : SchemeOver} {a b : A ⟶ B}
    (h : ∀ (T : Site) [IsLocalRing T.unop] (u : space T ⟶ A), u ≫ a = u ≫ b) :
    a = b := by
  apply over_ext
  apply from_stalks
  intro x
  let T := asSite (A:=A) (A.left.fromSpecStalk x)
  let : IsLocalRing T.unop := inferInstanceAs (IsLocalRing (A.left.presheaf.stalk x))
  exact congrArg (fun v : space T ⟶ B => v.left) (h T (overSite (A:=A) (A.left.fromSpecStalk x)))

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
