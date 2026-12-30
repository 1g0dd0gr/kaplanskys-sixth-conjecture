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

public import LeanK6.Moduli.UniversalCurve.Representability.Points
public import LeanK6.Moduli.RootStacks.Ratios.Sheaf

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

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

def eraseFamily (X : Family (m+1) S) : Family m S where
  domain := X.domain
  cover := X.cover
  data f h := (X.data f h).erase
  change f h g := (X.change f h g).erase

def forget : CrossRatios (m+1) S → CrossRatios m S :=
  Quotient.map eraseFamily (fun _ _ h => fun f hx hy => (h f hx hy).erase)

theorem forget_pull (x : CrossRatios (m+1) S) (f : T ⟶ S) :
    forget (pull f x) = pull f (forget x) := Quotient.inductionOn x fun _ => rfl

theorem forget_global (d : Data (m+1) S.unop) : forget (global (S:=S) d) = global d.erase := rfl

structure Motion (m : ℕ) (S : Site) where
  base : Family m S
  moving : ∀ {T : Site} (f : T ⟶ S) (h : base.domain f), Data.Moving (base.data f h)
  change : ∀ {T U : Site} (f : T ⟶ S) (hf : base.domain f) (g : U ⟶ T),
    ((moving f hf).push g.unop.hom.toRingHom).Match
      (moving (g ≫ f) (base.domain.downward_closed hf g))

namespace Motion

def augment (X : Motion m S) : Family (m+1) S where
  domain := X.base.domain
  cover := X.base.cover
  data f h := (X.moving f h).augment
  change f hf g := ((X.moving f hf).augment_push g.unop.hom.toRingHom).trans
    (Data.Moving.augment_iff.mpr ⟨X.base.change f hf g,X.change f hf g⟩)

def extract (X : Family (m+1) S) : Motion m S where
  base := eraseFamily X
  moving f h := (X.data f h).extra
  change f hf g := (X.change f hf g).extra

def restrict (X : Motion m S) (f : T ⟶ S) : Motion m T where
  base := X.base.restrict f
  moving g h := X.moving (g ≫ f) h
  change g h k := X.change (g ≫ f) h k

theorem rel_iff (X Y : Motion m S) :
    X.augment.Rel Y.augment ↔ X.base.Rel Y.base ∧
      ∀ {T : Site} (f : T ⟶ S) (h : X.base.domain f) (g : Y.base.domain f),
        (X.moving f h).Match (Y.moving f g) :=
  ⟨fun e => ⟨fun f h g => (Data.Moving.augment_iff.mp (e f h g)).1,
    fun f h g => (Data.Moving.augment_iff.mp (e f h g)).2⟩,
   fun e => fun f h g => Data.Moving.augment_iff.mpr ⟨e.1 f h g,e.2 f h g⟩⟩

def classes (m : ℕ) (S : Site) : Setoid (Motion m S) :=
  Setoid.comap augment (Family.classes (m+1) S)

def ofData {d : Data m S.unop} (p : Data.Moving d) : Motion m S where
  base := Family.single d
  moving f _ := p.push f.unop.hom.toRingHom
  change _ _ _ _ _ _ := rfl

def marked (X : Family m S) (l : Option (Fin m)) : Motion m S where
  base := X
  moving f h := Data.Moving.marked (X.data f h) l
  change f h g := by
    rw [Data.Moving.push_marked]
    exact Data.Moving.Match.mark (X.change f h g) l

end Motion

abbrev Sections (m : ℕ) (S : Site) := Quotient (Motion.classes m S)

def Motion.value (X : Motion m S) : Sections m S := Quotient.mk _ X

theorem Motion.eq_iff (X Y : Motion m S) :
    X.value = Y.value ↔ X.augment.Rel Y.augment := Quotient.eq

def projection : Sections m S → CrossRatios m S :=
  Quotient.map Motion.base (fun X Y h => ((Motion.rel_iff X Y).mp h).1)

def restrict (f : T ⟶ S) : Sections m S → Sections m T :=
  Quotient.map (fun X => X.restrict f) (fun X Y h =>
    Family.Rel.restrict (X:=X.augment) (Y:=Y.augment) h f)

def oneMore (m : ℕ) (S : Site) : Sections m S ≃ CrossRatios (m+1) S where
  toFun := Quotient.map Motion.augment (fun _ _ h => h)
  invFun := Quotient.map Motion.extract fun _ _ h =>
    (Motion.rel_iff _ _).mpr ⟨fun f g k => (h f g k).erase,fun f g k => (h f g k).extra⟩
  left_inv z := Quotient.inductionOn z fun X =>
    (Motion.eq_iff _ _).mpr fun f g _ => Data.Moving.extra_augment (X.augment.data f g)
  right_inv x := Quotient.inductionOn x fun X =>
    (Family.eq_iff _ _).mpr fun f g _ => Data.Moving.extra_augment (X.data f g)

theorem projection_eq (x : Sections m S) : forget (oneMore m S x) = projection x :=
  Quotient.inductionOn x fun _ => rfl

theorem oneMore_restrict (f : T ⟶ S) (x : Sections m S) :
    oneMore m T (restrict f x) = pull f (oneMore m S x) :=
  Quotient.inductionOn x fun _ => rfl

theorem projection_restrict (f : T ⟶ S) (x : Sections m S) :
    projection (restrict f x) = pull f (projection x) :=
  Quotient.inductionOn x fun _ => rfl

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
