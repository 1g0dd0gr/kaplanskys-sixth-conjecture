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

public import LeanK6.Moduli.Stacks.StackMaps.RefinedArrow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure NaturalArrow (A D Z : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U)) where
  map : ∀ {K : Type} [CommRing K] [Algebra ℂ K], RefinedArrow A D p K → Z.R.Pt K
  natural : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) (w : RefinedArrow A D p K),
    Affine.push φ (map w) = map (RefinedArrow.push φ w)

variable {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
  {K : Type} [CommRing K] [Algebra ℂ K]

namespace NaturalArrow

@[ext] theorem ext {r s : NaturalArrow A D Z p}
    (h : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (w : RefinedArrow A D p K),
      r.map w = s.map w) : r = s := by
  cases r
  cases s
  congr
  funext K _ _ w
  exact h K w

def app (r : NaturalArrow A D Z p) (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v) : Z.R.Pt K :=
  r.map ⟨u,v,a,d,h,k⟩

def asMap (r : NaturalArrow A D Z p) : NaturalMap (RefinedArrow.space A D p) Z.R where
  app z := r.map (RefinedArrow.unpack z)
  push_app φ z := r.natural φ (RefinedArrow.unpack z)

def ofMap (f : NaturalMap (RefinedArrow.space A D p) Z.R) : NaturalArrow A D Z p where
  map w := f.app w.pack
  natural φ w := by rw [f.push_app,RefinedArrow.push_pack]

@[simp] theorem asMap_ofMap (f : NaturalMap (RefinedArrow.space A D p) Z.R) :
    (ofMap (Z:=Z) f).asMap = f := by
  apply NaturalMap.ext
  intro K _ _ z
  exact congrArg f.app (RefinedArrow.pack_unpack z)

@[simp] theorem ofMap_asMap (r : NaturalArrow A D Z p) : ofMap r.asMap = r := rfl

def equiv (A D Z : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U)) :
    NaturalArrow A D Z p ≃ NaturalMap (RefinedArrow.space A D p) Z.R where
  toFun := asMap
  invFun := ofMap
  left_inv := ofMap_asMap
  right_inv := asMap_ofMap

def yoneda (A D Z : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U)) :
    NaturalArrow A D Z p ≃ Z.R.Pt (RefinedArrow.space A D p).Coord :=
  (equiv A D Z p).trans (NaturalMap.yoneda _ _)

end NaturalArrow

namespace ArrowTable

def asRegular (r : ArrowTable A D Z W p) : Regular (RefinedArrow.space A D p) Z.R where
  pol := r.pol
  lands K _ _ z := by
    have h : (fun j => aeval (RefinedArrow.unpack z).pack.val (r.pol j)) ∈ Z.R.locus K :=
      r.lands K _ _ _ _ (RefinedArrow.unpack z).source (RefinedArrow.unpack z).target
    rw [RefinedArrow.pack_unpack] at h
    exact h

def ofRegular (g : Regular (RefinedArrow.space A D p) Z.R) : ArrowTable A D Z W p where
  pol := g.pol
  lands K _ _ u v a d h k := g.lands K (RefinedArrow.pack (A:=A) (D:=D) (p:=p) ⟨u,v,a,d,h,k⟩)

def equiv (A D Z : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U)) :
    ArrowTable A D Z W p ≃ Regular (RefinedArrow.space A D p) Z.R where
  toFun := asRegular
  invFun := ofRegular
  left_inv _ := rfl
  right_inv _ := rfl

def toNatural (r : ArrowTable A D Z W p) : NaturalArrow A D Z p :=
  NaturalArrow.ofMap r.asRegular.toNatural

theorem toNatural_app (r : ArrowTable A D Z W p) (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v) :
    r.toNatural.app u v a d h k = r.app u v a d h k := rfl

theorem toNatural_eq_iff (r s : ArrowTable A D Z W p) :
    r.toNatural = s.toNatural ↔ ∀ i, r.pol i - s.pol i ∈ (RefinedArrow.space A D p).relations := by
  rw [← (NaturalArrow.equiv A D Z p).injective.eq_iff]
  change (NaturalArrow.ofMap (Z:=Z) r.asRegular.toNatural).asMap =
    (NaturalArrow.ofMap (Z:=Z) s.asRegular.toNatural).asMap ↔ _
  rw [NaturalArrow.asMap_ofMap,NaturalArrow.asMap_ofMap]
  exact Regular.toNatural_eq_iff _ _

end ArrowTable

namespace NaturalArrow

def table (r : NaturalArrow A D Z p) : ArrowTable A D Z W p :=
  ArrowTable.ofRegular r.asMap.regular

@[simp] theorem table_toNatural (r : NaturalArrow A D Z p) : r.table.toNatural = r := by
  change ofMap r.asMap.regular.toNatural = r
  rw [NaturalMap.regular_toNatural,ofMap_asMap]

theorem table_app (r : NaturalArrow A D Z p) (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v) :
    r.table.app u v a d h k = r.app u v a d h k :=
  congrArg (fun m : NaturalArrow A D Z p => m.app u v a d h k) r.table_toNatural

end NaturalArrow
end LeanK6.Divisibility.Algebraic
end
