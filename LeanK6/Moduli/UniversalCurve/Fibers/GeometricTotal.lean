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

public import LeanK6.Moduli.UniversalCurve.Fibers.GeometricIsomorphism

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

variable {m : ℕ} (hm : 2 ≤ m)

theorem rigid_total (x y : A ⟶ M m) (t : x = y)
    (z : Pull.curve hm x ≅ Pull.curve hm y)
    (hb : z.hom ≫ Pull.π hm y = Pull.π hm x)
    (hs : ∀ i, Pull.mark hm x i ≫ z.hom = Pull.mark hm y i)
    (rigid : ∀ w : Pull.curve hm x ≅ Pull.curve hm x, w.hom ≫ Pull.π hm x = Pull.π hm x →
      (∀ i, Pull.mark hm x i ≫ w.hom = Pull.mark hm x i) → w.hom = 𝟙 _) :
    z.hom ≫ Pull.total hm y = Pull.total hm x := by
  subst y
  rw [rigid z hb hs,Category.id_comp]

theorem geom_total {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K] (d d' : Data m K)
    (e : Geometry.curve hm d ≅ Geometry.curve hm d')
    (hb : e.hom ≫ Geometry.π hm d' = Geometry.π hm d)
    (hs : ∀ i, FamilyOf.mark (X:=spec K) hm d i ≫ e.hom = FamilyOf.mark (X:=spec K) hm d' i) :
    e.hom ≫ FamilyOf.total (X:=spec K) hm d' = FamilyOf.total (X:=spec K) hm d := by
  have eq : FamilyOf.base (X:=spec K) hm d = FamilyOf.base (X:=spec K) hm d' :=
    congrArg (classify hm (spec K)).symm (global_iff.mpr (geom_eq hm d d' e hb hs))
  exact rigid_total hm _ _ eq e hb hs (geom_rigid hm d)

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
