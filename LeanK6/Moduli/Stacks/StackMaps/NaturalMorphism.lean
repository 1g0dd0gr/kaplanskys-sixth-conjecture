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

public import LeanK6.Moduli.Stacks.StackMaps.NaturalArrow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure NaturalFunctorLaws {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
    (z : NaturalMap W Z.U) (r : NaturalArrow A D Z p) (K : Type) [CommRing K] [Algebra ℂ K] :
    Prop where
  source : ∀ (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K) h k,
    Z.s.app (r.app u v a d h k) = z.app u
  target : ∀ (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K) h k,
    Z.t.app (r.app u v a d h k) = z.app v
  unit : ∀ (u : W.Pt K),
    r.app u u (A.e.app (Affine.left (p.app u))) (D.e.app (Affine.right (p.app u)))
      (ArrowTable.source_unit (A:=A) (D:=D) _) (ArrowTable.target_unit (A:=A) (D:=D) _) =
      Z.e.app (z.app u)
  comp : ∀ (u v w : W.Pt K) (a b : A.R.Pt K) (d e : D.R.Pt K)
    (ha : A.t.app a = A.s.app b) (hd : D.t.app d = D.s.app e)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v)
    (l : Affine.pair (A.s.app b) (D.s.app e) = p.app v)
    (m : Affine.pair (A.t.app b) (D.t.app e) = p.app w),
    r.app u w (A.mul a b ha) (D.mul d e hd)
      (ArrowTable.source_mul ha hd h) (ArrowTable.target_mul ha hd m) =
      Z.mul (r.app u v a d h k) (r.app v w b e l m)
        ((target u v a d h k).trans (source v w b e l m).symm)

structure NaturalMorphism (A D Z : Presentation) where
  W : Affine
  hW : Smooth W (A.dim+D.dim)
  p : Regular W (A.U.prod D.U)
  hp : Etale p
  cover : Function.Surjective p.map
  z : NaturalMap W Z.U
  r : NaturalArrow A D Z p
  laws : ∀ (K : Type) [CommRing K] [Algebra ℂ K], NaturalFunctorLaws z r K

variable {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
  {K : Type} [CommRing K] [Algebra ℂ K]

theorem FunctorLaws.iff_natural {z : Regular W Z.U} {r : ArrowTable A D Z W p} :
    FunctorLaws z r K ↔ NaturalFunctorLaws z.toNatural r.toNatural K :=
  ⟨fun h => ⟨h.source,h.target,h.unit,h.comp⟩,fun h => ⟨h.source,h.target,h.unit,h.comp⟩⟩

def Morphism.toNatural (f : Morphism A D Z) : NaturalMorphism A D Z where
  W := f.W
  hW := f.hW
  p := f.p
  hp := f.hp
  cover := f.cover
  z := f.z.toNatural
  r := f.r.toNatural
  laws K _ _ := FunctorLaws.iff_natural.mp (f.laws K)

namespace NaturalMorphism

variable (f : NaturalMorphism A D Z)

def toMorphism : Morphism A D Z where
  W := f.W
  hW := f.hW
  p := f.p
  hp := f.hp
  cover := f.cover
  z := f.z.regular
  r := f.r.table
  laws K _ _ := by
    apply FunctorLaws.iff_natural.mpr
    rw [NaturalMap.regular_toNatural,NaturalArrow.table_toNatural]
    exact f.laws K

theorem obj (x : f.W.Pt K) : f.toMorphism.z.app x = f.z.app x :=
  f.z.regular_app x

theorem arrow (u v : f.W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = f.p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = f.p.app v) :
    f.toMorphism.r.app u v a d h k = f.r.app u v a d h k :=
  f.r.table_app u v a d h k

@[simp] theorem toMorphism_toNatural : f.toMorphism.toNatural = f := by
  cases f
  simp only [toMorphism,Morphism.toNatural,NaturalMap.regular_toNatural,
    NaturalArrow.table_toNatural]

end NaturalMorphism

theorem Morphism.toNatural_surjective (A D Z : Presentation) :
    Function.Surjective (Morphism.toNatural (A:=A) (D:=D) (Z:=Z)) :=
  fun f => ⟨f.toMorphism,f.toMorphism_toNatural⟩

end LeanK6.Divisibility.Algebraic
end
