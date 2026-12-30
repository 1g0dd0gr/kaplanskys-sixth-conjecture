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

public import LeanK6.Moduli.NormalizedBoundary.UniversalMapping

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

variable {L P : X ⟶ diagram m r} (a : L ≫ forget m r ⟶ P ≫ forget m r)
  (e : ∀ {S : Site} (x : Test X S), (send L x).components = (send P x).components)

theorem projected_square (x : Test X S) (f : T ⟶ S) :
    onObj a ((res X f).obj x) ≫ (transition P x f).map =
      (transition L x f).map ≫ (onObj a x).restrict f := by
  rw [← projected_change,← projected_change]
  exact cell_eval (a.as.naturality f.op.toLoc) x

def recoverArrow (u : Base) : L.app u ⟶ P.app u :=
  Cat.Hom₂.ofNatTrans {
    app := fun x => (show send L x ⟶ send P x from ⟨onObj a x,e x⟩)
    naturality := fun _ _ h => Object.Hom.ext ((a.as.app u).toNatTrans.naturality h) }

def recoverMap : L ⟶ P where
  as := {
    app := recoverArrow a e
    naturality := by
      intro u v f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact Object.Hom.ext (projected_square a x f.as.unop) }

theorem recoverMap_eq :
    (Bicategory.postcomp X (forget m r)).map (recoverMap a e) = a := by
  apply StrongTrans.homCategory.ext
  intro u
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  rfl

variable {F : X ⟶ (roots m r).diagram}

namespace Mappings

variable {A B : Mappings F}

def of_system (k : system A = system B) : A ⟶ B := by
  let u := A.hom ≫ (modificationIso B.hom).inv
  have h {S : Site} (x : Test X S) : (send A.left x).components = (send B.left x).components :=
    congrArg (fun p : System F => (p.point x).val) k
  refine CostructuredArrow.homMk (recoverMap u h) ?_
  rw [recoverMap_eq]
  exact (Category.assoc _ _ _).trans
    ((congrArg (A.hom ≫ ·) (modificationIso B.hom).inv_hom_id).trans (Category.comp_id _))

def project (F : X ⟶ (roots m r).diagram) : Mappings F ⥤ Discrete (System F) where
  obj A := .mk (system A)
  map a := eqToHom (congrArg Discrete.mk (same a))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def fullyFaithful (F : X ⟶ (roots m r).diagram) : (project F).FullyFaithful where
  preimage a := of_system (Discrete.eq_of_hom a)
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := ext _ _

instance equivalence (F : X ⟶ (roots m r).diagram) : (project F).IsEquivalence where
  faithful := (fullyFaithful F).faithful
  full := (fullyFaithful F).full
  essSurj := ⟨fun p => ⟨realize p.as,⟨eqToIso (congrArg Discrete.mk (system_realize p.as))⟩⟩⟩

def discrete (F : X ⟶ (roots m r).diagram) : Mappings F ≌ Discrete (System F) :=
  (project F).asEquivalence

end Mappings
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
