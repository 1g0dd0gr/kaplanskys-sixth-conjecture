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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationSmall
public import LeanK6.Moduli.UniversalCurve.Deformations.SocleFlat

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

variable [IsLocalRing X.unop]

def Above (p : A ⟶ space X) (u : space Y ⟶ A) : Prop :=
  ∀ a ∈ IsLocalRing.maximalIdeal X.unop, (toBase p u).unop.hom a = 0

theorem Above.restrict (h : Above p u) (f : Z ⟶ Y) : Above p (send f ≫ u) := by
  intro a ha
  rw [toBase_apply,h a ha,map_zero]

structure Direction (p : A ⟶ space X) (F G : A ⟶ line S) where
  r : X.unop
  nz : r ≠ 0
  small : ∀ a : X.unop, a ≠ 0 → a ∣ r
  coeff : ∀ c : Cell F G, c.T.unop
  scale : ∀ c : Cell F G, c.gap = (toBase p c.u).unop.hom r * coeff c

theorem exists_direction {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop}
    {F G : FamilyOf.curve (X:=X) hm d ⟶ line S}
    (h : Parallel F G) (ne : F ≠ G) (k : Small (FamilyOf.π hm d) F G) :
    Nonempty (Direction (FamilyOf.π hm d) F G) := by
  obtain ⟨r,v,w⟩ := obtain_small h ne k
  choose c e using fun s => k.divides h s r v
  exact ⟨r,v,w,c,e⟩

namespace Direction

variable (d : Direction p F G)

theorem evaluate {f : Z ⟶ Y} (h : Above p (send f ≫ u)) (l : Flat (u ≫ p).left)
    {s : Y.unop} (e : (toBase p u).unop.hom d.r * s = 0) : f.unop.hom s = 0 := by
  have a : Flat (send (toBase p u)).left := by rw [toBase_eq];exact l
  have t := (socle_flat d.r d.nz d.small _ a s).mp e
  have r : (IsLocalRing.maximalIdeal X.unop).map (toBase p u).unop.hom.toRingHom ≤
      RingHom.ker f.unop.hom.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change f.unop.hom ((toBase p u).unop.hom b) = 0
    rw [← toBase_apply,h b hb]
  exact r t

omit [IsLocalRing X.unop] in
theorem along (c : Cell F G) (g : Z ⟶ c.T) :
    g.unop.hom c.gap =
      (toBase p (send g ≫ c.u)).unop.hom d.r * g.unop.hom (d.coeff c) := by
  rw [toBase_apply,d.scale,map_mul]

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
