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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationMarks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

open FamilyOf
variable {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop} {D : Distance m}
variable {F G : curve (X:=X) hm d ⟶ line S}

variable [IsLocalRing X.unop] {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable (k : Test hm d D F G) (q : Direction (π hm d) F G)
  (v : spec K ⟶ X) (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0)

local instance : Flat (π (X:=X) hm d).left := FamilyOf.flat hm d

namespace Test

theorem zero_at (u : space (spec K) ⟶ curve hm d) (a : Above (π hm d) u)
    {b : Bool} {z : K} (l : Has F u b z) : q.rate k.parallel a l = 0 := by
  let v := toBase (π hm d) u
  have w : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0 := a
  obtain ⟨t,tu,tb⟩ := (baseChange_cartesian hm d v).exists_lift u (𝟙 _) (by
    rw [Category.id_comp]
    exact (toBase_eq (π hm d) u).symm)
  have r : Has (projectTo hm (imageOf d v) D.ne) t b z :=
    (has_change hm d D v t b z).mpr (by rw [tu];exact (k.axis u b z).mp l)
  obtain ⟨g,eg⟩ := r
  have i : g = 𝟙 (spec K) := by
    apply send_injective
    have s := congrArg (· ≫ proj (spec K)) eg
    rw [Category.assoc,project_base,tb,ProjectiveLine.over] at s
    exact s.symm.trans ((algSpec (CommRingCat.of ℂ)).map_id _).symm
  subst g
  have r' := k.has_point v _ _ _ _ eg
  have a' := above_change (hm:=hm) (d:=d) v w t
  exact (k.congr_rate q (i:=a) (a:=l) (j:=a') (c:=r') tu.symm).trans
    (k.vanishes q v w t b z eg)

include k in
theorem zero_coefficient (c : Cell F G) (g : spec K ⟶ c.T)
    (l : ∀ a ∈ IsLocalRing.maximalIdeal X.unop, (g ≫ toBase (π hm d) c.u).unop.hom a = 0) :
    g.unop.hom (q.coeff c) = 0 := by
  have a : Above (π hm d) (send g ≫ c.u) := by
    intro b hb
    rw [toBase_restrict]
    exact l b hb
  exact (q.at_cell k.parallel a (c.first.restrict g) c g rfl rfl).symm.trans
    (k.zero_at q _ a (c.first.restrict g))

end Test

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
