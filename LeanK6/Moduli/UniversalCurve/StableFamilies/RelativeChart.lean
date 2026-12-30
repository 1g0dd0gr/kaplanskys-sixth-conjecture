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

namespace RelativeChart

open Windows Data.Moving FamilyOf

variable {m : ℕ} {T : Tree m} {d : Data m X.unop} (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T)

abbrev ring := Coordinate hm h q

abbrev patch := relativeSpec X (ring hm h q)

def foot : patch hm h q ⟶ X := structureArrow X _

abbrev Pair (Y : Site) := Σ f : Y ⟶ X, Plane hm (h.push f.unop.hom.toRingHom) q

def values (Y : Site) : (Y ⟶ patch hm h q) ≃ Pair hm h q Y :=
  (testEquiv X (ring hm h q)).trans
    (Equiv.sigmaCongrRight fun f => algebraicChart hm q h f)

theorem values_base (g : Y ⟶ patch hm h q) : (values hm h q Y g).1 = g ≫ foot hm h q := rfl

theorem values_natural (g : Y ⟶ patch hm h q) (f : Z ⟶ Y) :
    (values hm h q Z (f ≫ g)).2 =
      Windows.push hm _ f.unop.hom.toRingHom q (values hm h q Y g).2 :=
  algebraic_chart_natural hm q h (g ≫ foot hm h q) f (convert X (ring hm h q) g)

def view (x : Pair hm h q Y) : space Y ⟶ FamilyOf.curve hm d :=
  FamilyOf.raw hm d x.1 (Data.Moving.point (ofPlane hm _ q x.2))

theorem view_base (x : Pair hm h q Y) : view hm h q x ≫ π hm d = send x.1 :=
  FamilyOf.raw_base hm d x.1 _

theorem injective : Function.Injective (view (Y:=Y) hm h q) := by
  rintro ⟨f,x⟩ ⟨g,y⟩ e
  have t : f = g := send_injective ((view_base hm h q ⟨f,x⟩).symm.trans
    ((congrArg (· ≫ π hm d) e).trans (view_base hm h q ⟨g,y⟩)))
  subst g
  have k : x = y := place_injective (X:=Y) hm _ q
    (congrArg (embed (S:=Y) _) (FamilyOf.raw_injective hm d f e))
  rw [k]

def point (g : Y ⟶ patch hm h q) : space Y ⟶ FamilyOf.curve hm d :=
  view hm h q (values hm h q Y g)

theorem change (g : Y ⟶ patch hm h q) (f : Z ⟶ Y) :
    send f ≫ point hm h q g = point hm h q (f ≫ g) := by
  rw [point,view,FamilyOf.raw_pull,point,view,values_natural]
  exact congrArg (FamilyOf.raw hm d (f ≫ (values hm h q Y g).1))
    (point_eq.mpr (plane_natural _ _ _ _ _))

def ι : space (patch hm h q) ⟶ FamilyOf.curve hm d :=
  point hm h q (𝟙 _)

theorem on_chart (g : Y ⟶ patch hm h q) : send g ≫ ι hm h q = point hm h q g := by
  rw [ι,change,Category.comp_id]

theorem base : ι hm h q ≫ π hm d = send (foot hm h q) := by
  rw [ι,point,view_base,values_base,Category.id_comp]

end RelativeChart

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
