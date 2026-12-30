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

public import LeanK6.Moduli.RootStacks.Ratios.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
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


namespace Line

def chart (m : ℕ) (_ : Unit) : Site := op (CommAlgCat.of ℂ (MvPolynomial (Cut m) ℂ))

abbrev Point (m : ℕ) (S : Site) := RootComparison.Etale.Coordinates (chart m) S

def point (a : Index m → S.unop) : Point m S :=
  ⟨(),(CommAlgCat.ofHom (MvPolynomial.aeval (R:=ℂ) (fun D => a (.inr D)))).op⟩

def coord (x : Point m S) (k : Index m) : S.unop :=
  k.elim (fun _ => 0) fun D => x.point.unop.hom (MvPolynomial.X D)

theorem coord_point (a : Index m → S.unop) (h : ∀ i, a (.inl i) = 0)
    (k : Index m) : coord (point (S:=S) a) k = a k := by
  rcases k with i|D
  · exact (h i).symm
  exact MvPolynomial.aeval_X _ _

theorem coord_pull (x : Point m S) (f : T ⟶ S) (k : Index m) :
    coord (x.pull f) k = f.unop.hom (coord x k) := by
  rcases k with i|D
  · exact (map_zero _).symm
  rfl

structure Arrow (x y : Point m S) where
  scale : Index m → S.unopˣ
  sections : ∀ k, (scale k : S.unop) * coord y k = coord x k

namespace Arrow
variable {x y z : Point m S}

@[ext] theorem ext {p q : Arrow x y} (h : ∀ k, p.scale k = q.scale k) : p = q := by
  cases p
  cases q
  congr
  exact funext h

def id (x : Point m S) : Arrow x x := ⟨fun _ => 1,fun _ => one_mul _⟩

def join (p : Arrow x y) (q : Arrow y z) : Arrow x z where
  scale k := p.scale k * q.scale k
  sections k := by rw [Units.val_mul,mul_assoc,q.sections,p.sections]

def inverse (p : Arrow x y) : Arrow y x where
  scale k := (p.scale k)⁻¹
  sections k := by rw [← p.sections,← mul_assoc,Units.inv_mul,one_mul]

def push (p : Arrow x y) (f : T ⟶ S) : Arrow (x.pull f) (y.pull f) where
  scale k := Units.map f.unop.hom.toMonoidHom (p.scale k)
  sections k := by rw [coord_pull,coord_pull,← p.sections,map_mul]; rfl

end Arrow

instance groupoid : Groupoid.{0} (Point m S) where
  Hom := Arrow
  id := Arrow.id
  comp := Arrow.join
  inv := Arrow.inverse
  id_comp _ := Arrow.ext fun _ => one_mul _
  comp_id _ := Arrow.ext fun _ => mul_one _
  assoc _ _ _ := Arrow.ext fun _ => mul_assoc _ _ _
  inv_comp _ := Arrow.ext fun _ => inv_mul_cancel _
  comp_inv _ := Arrow.ext fun _ => mul_inv_cancel _

def atlas (m : ℕ) : Atlas where
  I := Unit
  C := chart m
  cat _ := groupoid
  map {_ _} f {_ _} p := (show Arrow _ _ from p).push f
  map_id _ _ := Arrow.ext fun _ => map_one _
  map_comp {_ _} _ {_ _ _} _ _ := Arrow.ext fun _ => map_mul _ _ _
  unit _ := Arrow.ext fun _ => Units.ext rfl
  chain {_ _ _} _ _ {_ _} _ := Arrow.ext fun _ => Units.ext rfl

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
