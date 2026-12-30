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

public import LeanK6.Moduli.NormalizedBoundary.UniversalSystem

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

abbrev Mappings (F : X ⟶ (roots m r).diagram) :=
  CostructuredArrow (Bicategory.postcomp X (forget m r)) F

abbrev send (L : X ⟶ diagram m r) (x : Test X S) : Object m r S :=
  (L.app (.mk (op S))).toFunctor.obj x

abbrev onObj {F G : X ⟶ (roots m r).diagram} (a : F ⟶ G) (x : Test X S) :
    value F x ⟶ value G x := (a.as.app (.mk (op S))).toNatTrans.app x

abbrev arrow {L P : X ⟶ diagram m r} (a : L ⟶ P) (x : Test X S) :
    send L x ⟶ send P x := (a.as.app (.mk (op S))).toNatTrans.app x

def onObjIso {F G : X ⟶ (roots m r).diagram} (a : F ⟶ G) (x : Test X S) :
    value F x ≅ value G x := asIso (onObj a x)

def modificationIso {F G : X ⟶ (roots m r).diagram} (a : F ⟶ G) : F ≅ G :=
  StrongTrans.isoMk (fun u => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => onObjIso a x)
      (fun h => (a.as.app u).toNatTrans.naturality h))) (fun f => a.as.naturality f)

def transition (L : X ⟶ diagram m r) (x : Test X S) (f : T ⟶ S) :
    send L ((res X f).obj x) ⟶ (send L x).restrict f :=
  (L.naturality f.op.toLoc).hom.toNatTrans.app x

theorem projected_change (L : X ⟶ diagram m r) (x : Test X S) (f : T ⟶ S) :
    change (L ≫ forget m r) x f = (transition L x f).map := by
  change 𝟙 _ ≫ (transition L x f).map ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp,Category.comp_id]

variable {F : X ⟶ (roots m r).diagram}

namespace Mappings

def system (L : Mappings F) : System F where
  point x := Fiber.change (onObj L.hom x) (send L.left x).point
  agree {S} _ _ u := Object.Hom.agree ((L.left.app (.mk (op S))).toFunctor.map u)
  base x f := (transition L.left x f).agree

def realize (p : System F) : Mappings F := CostructuredArrow.mk p.factor.hom

theorem system_realize (p : System F) : system (realize p) = p :=
  System.ext fun _ => rfl

variable {L P : Mappings F}

theorem ext (a b : L ⟶ P) : a = b := by
  apply CostructuredArrow.hom_ext
  apply StrongTrans.homCategory.ext
  intro u
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  have e := (CostructuredArrow.w a).trans (CostructuredArrow.w b).symm
  have h := cell_eval (congrArg (fun z => z.as.app u) e) x
  exact Object.Hom.ext ((cancel_mono (onObj P.hom x)).mp h)

theorem same (a : L ⟶ P) : system L = system P :=
  System.ext fun x => (arrow a.left x).agree

end Mappings
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
