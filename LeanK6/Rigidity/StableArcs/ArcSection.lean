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

public import LeanK6.Rigidity.StableArcs.ArcRatios

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


namespace Family
variable {P : Pattern m} (X : Family P R)

def W (k : Fin m) : Rˣ := (X.finite k).unit

def G {i j : Fin m} (h : i ≠ j) : Rˣ := (X.gap_unit h).unit

theorem read_eq (h : i ≠ j) (g : P.near i → P.near j → P.near k) :
    X.ratios.read i k j * (X.gap i j * X.w k) = X.pair i k j * X.w j := by
  have e : X.ratios.Reads i k j (X.ratios.read i k j) := Ratios.Data.reads (X.den_unit h g)
  change X.num i k j = _ * X.den i k j at e
  rw [num,den,ite_eq_right h,ite_eq_right h] at e
  have s : X.pair i j k = X.gap i j := by
    rw [pair,ite_eq_right (fun t => t.2.2 (g t.1 t.2.1))]
  rw [s] at e
  exact e.symm

def normalUnit (A : Axis P.seam) : Rˣ :=
  (X.G A.below.ne * X.W A.k) * (X.G A.above.ne * X.W A.j)⁻¹

theorem normal_mul (A : Axis P.seam) :
    (X.normalUnit A : R) * X.δ = X.ratios.read A.i A.j A.k := by
  have hi := P.in_block.mp A.below.left
  have hj := P.in_block.mp A.below.right
  have hk := P.axis_far A
  have e := X.read_eq A.above.ne (k := A.j) (fun _ _ => hj)
  rw [pair,ite_eq_left ⟨hi,hj,hk⟩] at e
  apply (X.G A.above.ne * X.W A.j).isUnit.mul_left_inj.mp
  refine Eq.trans ?_ e.symm
  rw [normalUnit,Units.val_mul,show ∀ u v t d : R, u * v * t * d = t * u * (v*d) by
    intros; ring]
  rw [Units.inv_mul, mul_one,Units.val_mul]
  change X.δ * (X.gap A.i A.j * X.w A.k) = _
  ring

def model : Coarse P.chart R := X.fits.chart

theorem transverse :
    (X.normalUnit (axis P.seam) : R) * X.δ = X.model.normal P.seam := by
  exact X.normal_mul (axis P.seam)

theorem other_unit (D : Cut m) (h : D ≠ Tree.cut P.seam) :
    X.model.sectionAt (.inr D) = 1 := by
  apply Coarse.section_outside
  intro v
  exact h (congrArg Tree.cut (P.only (D.strand v)))

def sections (z : Index m) : R :=
  z.elim (fun _ => 0) (fun D => if D = Tree.cut P.seam then X.δ else 1)

def multipliers (f : Option (Fin m) → Rˣ) (z : Index m) : Rˣ :=
  z.elim f (fun D => if D = Tree.cut P.seam then X.normalUnit (axis P.seam) else 1)

def framed (f : Option (Fin m) → Rˣ) : Frame P.chart 1 R where
  base := X.model
  coeff := X.multipliers f
  sectionVal := X.sections
  power z := by
    rw [pow_one]
    rcases z with i|D
    · exact mul_zero _
    simp only [multipliers,sections,Sum.elim_inr]
    by_cases h : D = Tree.cut P.seam
    · subst D
      simp only [ite_true,X.model.section_node,X.transverse]
    rw [ite_eq_right h,ite_eq_right h,Units.val_one,mul_one,X.other_unit D h]
  mark _ := rfl

theorem seam_eq (f : Option (Fin m) → Rˣ) :
    (X.framed f).sectionVal (.inr (Tree.cut P.seam)) = X.δ := by
  simp only [framed,sections,Sum.elim_inr,ite_true]

end Family

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
