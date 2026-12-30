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

public import LeanK6.InvariantTensors.Contractions.Ambient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The finite tensor-gauge polynomials of §5.3

Every source and target is a word of colors. There is only one change
of basis per color, including when the same color occurs many times or
on both sides. The matrix constraints include the backwards inverse too.

-/

noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open MvPolynomial LeanK6.GroundField

variable {I J K L : Type*} [Field K] [Field L] (d : I → ℕ)

/-- Component of a word with respect to the old or new tensor basis. -/
abbrev WordIndex (s : List I) := ∀ i : Fin s.length, Fin (d (s.get i))

/-- One entry of a forward (true) or inverse (false) change of basis. -/
abbrev GaugeIndex := Σ i : I, Bool × Fin (d i) × Fin (d i)

def matrixAt (g : GaugeIndex d → K) (i : I) (b : Bool) :=
  Matrix.of fun j k : Fin (d i) => g ⟨i,b,j,k⟩

def IsGauge (g : GaugeIndex d → K) : Prop :=
  ∀ (i : I) (b : Bool), matrixAt d g i b * matrixAt d g i (!b) = 1

/-- The equations cutting out a product of GL's. -/
def equation (x : GaugeIndex d) : MvPolynomial (GaugeIndex d) K :=
  let i := x.1
  let b := x.2.1
  let j := x.2.2.1
  let k := x.2.2.2
  (∑ r : Fin (d i), X ⟨i,b,j,r⟩ * X ⟨i,!b,r,k⟩) -
    if j = k then 1 else 0

theorem gauge_iff (ι : K →+* L) (g : GaugeIndex d → L) :
    IsGauge d g ↔ ∀ i, eval₂Hom ι g (equation d i) = 0 := by
  constructor
  · rintro h ⟨i,b,j,k⟩
    have he := congrArg (fun M => M j k) (h i b)
    simp only [equation,map_sub,map_sum,map_mul,eval₂Hom_X',apply_ite (eval₂Hom ι g),
      map_zero,map_one,sub_eq_zero]
    simpa only [matrixAt,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply] using he
  intro h i b
  ext j k
  simpa only [equation,map_sub,map_sum,map_mul,eval₂Hom_X',apply_ite (eval₂Hom ι g),
    map_zero,map_one,sub_eq_zero,matrixAt,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply]
    using h ⟨i,b,j,k⟩

def gaugeEquiv {g : GaugeIndex d → K} (h : IsGauge d g) (i : I) :
    (Fin (d i) → K) ≃ₗ[K] (Fin (d i) → K) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (matrixAt d g i true))
    (Matrix.mulVecLin (matrixAt d g i false))
    (by rw [← Matrix.mulVecLin_mul, show matrixAt d g i true * matrixAt d g i false = 1
      from h i true, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, show matrixAt d g i false * matrixAt d g i true = 1
      from h i false, Matrix.mulVecLin_one])

/-- Columns of the inverse are the desired new basis in old coordinates. -/
def latticeBasis {g : GaugeIndex d → K} (h : IsGauge d g) (i : I) :=
  (Pi.basisFun K (Fin (d i))).map (gaugeEquiv d h i).symm

theorem latticeBasis_repr {g : GaugeIndex d → K} (h : IsGauge d g)
    (i : I) (x : Fin (d i) → K) (j : Fin (d i)) :
    (latticeBasis d h i).repr x j = (matrixAt d g i true).mulVec x j := by
  rw [latticeBasis,Module.Basis.map_repr]
  simp [gaugeEquiv,Matrix.mulVecLin_apply]

theorem latticeBasis_column {g : GaugeIndex d → K} (h : IsGauge d g)
    (i : I) (j k : Fin (d i)) :
    latticeBasis d h i j k = matrixAt d g i false k j := by
  rw [latticeBasis,Module.Basis.map_apply]
  simp [gaugeEquiv,Matrix.mulVecLin_apply,Pi.basisFun_apply]

variable (s t : J → List I)

/-- Simultaneous coefficients of an arbitrary finite tuple of mixed tensors. -/
abbrev Coefficient := Σ j : J, WordIndex d (t j) × WordIndex d (s j)

def transformed (a : Coefficient d s t → K) (g : GaugeIndex d → K)
    (x : Coefficient d s t) : K :=
  let j := x.1
  ∑ u : WordIndex d (t j), ∑ v : WordIndex d (s j),
    (∏ i, matrixAt d g ((t j).get i) true (x.2.1 i) (u i)) *
    a ⟨j,u,v⟩ *
    (∏ i, matrixAt d g ((s j).get i) false (v i) (x.2.2 i))

def orbitPolynomial (a : Coefficient d s t → K)
    (x : Coefficient d s t) : MvPolynomial (GaugeIndex d) K :=
  let j := x.1
  ∑ u : WordIndex d (t j), ∑ v : WordIndex d (s j),
    (∏ i, X ⟨(t j).get i,true,x.2.1 i,u i⟩) *
    C (a ⟨j,u,v⟩) *
    (∏ i, X ⟨(s j).get i,false,v i,x.2.2 i⟩)

theorem orbit_eval (ι : K →+* L) (a : Coefficient d s t → K)
    (g : GaugeIndex d → L) (x : Coefficient d s t) :
    eval₂Hom ι g (orbitPolynomial d s t a x) =
      transformed d s t (ι ∘ a) g x := by
  simp only [orbitPolynomial,map_sum,map_mul,map_prod,eval₂Hom_X',eval₂Hom_C,
    transformed,matrixAt,Matrix.of_apply,Function.comp_apply]


/-- The operation in basis coordinates, using only basis vectors and their coefficient
functionals. This formula includes nullary tensors and the scalar trace pairing, and
imposes no compatibility between distinct colors. -/
def inBasis (a : Coefficient d s t → K)
    (b : ∀ i, Module.Basis (Fin (d i)) K (Fin (d i) → K))
    (x : Coefficient d s t) : K :=
  let j := x.1
  ∑ u : WordIndex d (t j), ∑ v : WordIndex d (s j),
    (∏ i, (b ((t j).get i)).repr (Pi.single (u i) 1) (x.2.1 i)) *
    a ⟨j,u,v⟩ *
    (∏ i, b ((s j).get i) (x.2.2 i) (v i))

theorem inBasis_eq (a : Coefficient d s t → K) {g : GaugeIndex d → K}
    (h : IsGauge d g) (x : Coefficient d s t) :
    inBasis d s t a (latticeBasis d h) x = transformed d s t a g x := by
  simp [inBasis,latticeBasis_column,latticeBasis_repr,transformed]

end LeanK6.IntegralTensors.Orbit
