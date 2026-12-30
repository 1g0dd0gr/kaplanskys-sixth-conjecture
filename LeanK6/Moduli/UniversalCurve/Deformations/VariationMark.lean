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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationReciprocal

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

variable {K : Type} [Field K] [Algebra ℂ K]
variable {a : space (spec K) ⟶ A}
variable [IsLocalRing X.unop]

theorem point_over (v : spec K ⟶ X)
    (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0) :
    (send v).left (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint X.unop := by
  let P := PrimeSpectrum.comap v.unop.hom.toRingHom (IsLocalRing.closedPoint K)
  change P = _
  apply PrimeSpectrum.ext
  apply le_antisymm (IsLocalRing.le_maximalIdeal P.isPrime.ne_top)
  intro b hb
  change v.unop.hom b ∈ IsLocalRing.maximalIdeal K
  rw [h b hb]
  exact zero_mem _

theorem lifts_section (v : spec K ⟶ X) (s : space X ⟶ A)
    (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0)
    (c : Cell F G) (f : spec K ⟶ c.T) (e : send v ≫ s = send f ≫ c.u) :
    ∃ g : X ⟶ c.T, s = send g ≫ c.u ∧ f = v ≫ g := by
  obtain ⟨g,l⟩ := open_lift c.u s (by
    rintro _ ⟨x,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint (R:=X.unop) x).map s.left.continuous).mem_open
      c.u.left.isOpenMap.isOpen_range
    rw [← point_over v h]
    exact ⟨(send f).left (IsLocalRing.closedPoint K),
      congrArg (fun z : space (spec K) ⟶ A => z.left (IsLocalRing.closedPoint K)) e.symm⟩)
  exact ⟨g,l,cancel c.u (by rw [send_comp,Category.assoc,← l,e])⟩

theorem Direction.at_mark [Flat p.left] (d : Direction p F G) (k : Parallel F G)
    (v : spec K ⟶ X) (s : space X ⟶ A) (sec : s ≫ p = 𝟙 _)
    (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0)
    (a : Above p (send v ≫ s)) {x : K} (r : Has F (send v ≫ s) b x)
    (eq : s ≫ F = s ≫ G) : d.rate k a r = 0 := by
  obtain ⟨c,f,l,e⟩ := point_cell k r
  obtain ⟨g,q,t⟩ := lifts_section v s h c f e
  have z := (c.test k g).mp (by rw [← q,eq])
  rw [d.along,← q] at z
  have flat : Flat (s ≫ p).left := by rw [sec]; exact inferInstanceAs (Flat (𝟙 (space X).left))
  rw [d.at_cell k a r c f l e,t]
  exact d.evaluate a flat z

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
