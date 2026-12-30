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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ExampleDiagram
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Stack

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.Example
open CategoryTheory
set_option synthInstance.maxSize 7000

open MvPolynomial

def identity (S : Affine) : Regular S S where
  pol := X
  lands _ _ _ x := by
    simp only [aeval_X]
    exact x.property

theorem identity_app (S : Affine) {K : Type} [CommRing K] [Algebra ℂ K] (x : S.Pt K) :
    (identity S).app x = x :=
  Subtype.ext (funext fun i => aeval_X x.val i)

theorem identity_etale (S : Affine) : Etale (identity S) := by
  intro x
  have hv : (identity S).jacobian x.val = id :=
    funext fun v => funext fun i => PolynomialData.jac_X i x.val v
  rw [hv,show (identity S).map x = x from identity_app S x]
  exact Set.bijOn_id _

def toPoint (S : Affine) : Regular S point where
  pol i := Fin.elim0 i
  lands _ _ _ _ j := Fin.elim0 j

theorem point_eq {K : Type} [CommRing K] [Algebra ℂ K] (x y : point.Pt K) : x = y :=
  Subtype.ext (funext fun j => Fin.elim0 j)

theorem finiteDiagonal : FiniteDiagonal (identity point) (identity point) := by
  apply finiteDiagonal_iff_valuativeDiagonal.mpr
  intro K _ _ _ O _ r _ _ i
  exact Fin.elim0 i

theorem proper : ProperByValuations (identity point) (identity point) := by
  apply valuative_iff_properByValuations.mp
  intro K _ _ _ O _ x
  exact ⟨x,identity_app _ x,fun i => Fin.elim0 i⟩

def family : Family terminal.space point where
  obj _ := star
  base _ _ := hom _ _
  unit _ := hom_eq _ _
  chain _ _ _ := hom_eq _ _

def chart : Representable terminal.space where
  U := point
  R := point
  a := family
  s := identity point
  t := identity point
  equiv {K} _ _ {x y} :=
    { toFun := fun _ => ⟨x,identity_app _ x,point_eq _ y⟩
      invFun := fun _ => hom _ _
      left_inv := fun _ => hom_eq _ _
      right_inv := fun _ => Subtype.ext (point_eq _ _) }
  natural := by intros; exact point_eq _ _
  dim := 0
  objects := point_smooth
  arrows := point_smooth
  source := identity_etale _
  target := identity_etale _
  diagonal := finiteDiagonal
  proper := proper

def charts (_ : Unit) := chart

theorem covered : Covered charts := by
  intro S n hs x
  let V : Neighborhoods charts S n :=
    { W := fun _ => S
      smooth := fun _ => hs
      p := fun _ => identity S
      etale := fun _ => identity_etale S
      cover := fun y => ⟨(),y,identity_app S y⟩
      z := fun _ => toPoint S }
  exact ⟨V,fun _ => ⟨hom _ _⟩⟩

theorem zero_vector (P : Presentation) (h : P.dim = 0) (v : P.V) : v = 0 := by
  have : Subsingleton (CoordSpace P.dim) := by
    rw [h]
    infer_instance
  exact Subsingleton.elim _ _

def zeroKahler (P : Presentation) (h : P.dim = 0) : ClosedHermitianForm P where
  c := P.objects.chart
  g := fun _ _ => 0
  smooth _ := contDiffOn_const
  hermitian _ _ _ _ _ := by simp
  positive _ _ _ v hv := (hv (zero_vector P h v)).elim
  closed _ _ _ _ _ _ := by simp [Linearization.dOmega,Linearization.fundamental]
  invariant := by intros; simp

def geometry : Geometry terminal.space where
  I := Unit
  chart := charts
  covers := covered
  disjoint := by intros; exact Subsingleton.elim _ _
  inhabited _ := ⟨chart.presentation.point.symm pointC⟩
  connected i x y := by
    have e : x = y := (charts i).presentation.point.injective (point_eq _ _)
    subst y
    exact ⟨𝟙 _⟩
  kahler _ := zeroKahler _ rfl

def stack : Stack.{0,0} where
  X := terminal
  geo := geometry

def map : Stack.Map stack stack stack :=
  terminalMap (Diagram.product diagram diagram)

end LeanK6.Divisibility.Algebraic.Fibered.Example
end
