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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RawClass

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

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

open Windows

variable [IsAlgClosed K]

theorem special_chart {z : PLine K} (g : special hm d V z) :
    ∃ (q : Slot (Data.Field.reconstruct d)) (a : spec K ⟶ Window.patch hm q),
      (constant z ≫ branch hm d V) ≫ FamilyOf.total (X:=spec K) hm d =
        send a ≫ Window.onto hm q := by
  have h : Special d (RingHom.id K) V z := by
    rcases g with ⟨i,t⟩|⟨N,t⟩
    · rw [← indexed_mark,← indexed_component,indexed_eq] at t
      exact .inl ⟨i,t⟩
    · rw [← indexed_node,← indexed_component,indexed_eq] at t
      exact .inr ⟨N,t⟩
  obtain ⟨p,e⟩ := Quotient.exists_rep (component d (RingHom.id K) V z)
  obtain ⟨q,l⟩ := at_special d hm p V z e h
  obtain ⟨a,k⟩ := (Window.image_iff (X:=spec K) hm q p).mp
    ((opening_iff hm p q).mpr ⟨Components.adapted d,l⟩)
  refine ⟨q,a,?_⟩
  rw [← indexed_component,← e,indexed_apply]
  apply (classify (Models.next hm) _).injective
  exact (FamilyOf.classify_raw (X:=spec K) hm d (𝟙 (spec K)) p).trans
    (k.trans (Window.classify_onto hm q a).symm)

theorem pointed_chart (x : (Geometry.curve hm d).left) :
    ∃ V : Vtx d, x ∈ locus hm d V ∧
    ∃ (q : Slot (Data.Field.reconstruct d)) (a : spec K ⟶ Window.patch hm q),
      send a ≫ Window.onto hm q ≫ Models.projection hm = FamilyOf.base (X:=spec K) hm d := by
  obtain ⟨V,h⟩ := joint hm d x
  obtain ⟨q,a,k⟩ := special_chart hm d V (three_special hm d V).2.2
  refine ⟨V,h,q,a,?_⟩
  rw [← Category.assoc,← k,Category.assoc,FamilyOf.total,← Pull.square,← Category.assoc]
  change ((constant _ ≫ branch hm d V) ≫ π hm d) ≫ _ = _
  rw [Category.assoc (constant _),branch_base,constant_base,Category.id_comp]

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
