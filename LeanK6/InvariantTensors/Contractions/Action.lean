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

public import LeanK6.InvariantTensors.Contractions.Tensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The product of the general linear groups on the summands (§5.3) -/
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing MvPolynomial

variable {I J : Type*} (p : ℕ) [hp : Fact p.Prime] (d : I → ℕ) (s t : J → List I)

/-- Both the change and its inverse have integral entries. -/
def IntegralGauge := {g : GaugeIndex d → PadicAlgCl p // IsGauge d g ∧
    ∀ i, 0 ≤ localValue p (g i)}

def entry (g : IntegralGauge p d) (i : GaugeIndex d) : integers p :=
  ⟨g.val i, (integral_iff p _).mpr (g.property.2 i)⟩

/-- The tensor representation written as linear polynomials over the
valuation ring. The same gauge acts in every occurrence of a given color. -/
def row (g : IntegralGauge p d) (x : Coefficient d s t) :
    Ambient p (Coefficient d s t) :=
  let j := x.1
  ∑ u : WordIndex d (t j), ∑ v : WordIndex d (s j),
    C ((∏ i, entry p d g ⟨(t j).get i,true,x.2.1 i,u i⟩) *
       (∏ i, entry p d g ⟨(s j).get i,false,v i,x.2.2 i⟩)) * X ⟨j,u,v⟩

def action (g : IntegralGauge p d) :
    Ambient p (Coefficient d s t) →+* Ambient p (Coefficient d s t) :=
  eval₂Hom C (row p d s t g)

theorem row_evaluation (g : IntegralGauge p d)
    (a : Coefficient d s t → PadicAlgCl p) (x : Coefficient d s t) :
    atTuple p a (row p d s t g x) = transformed d s t a g.val x := by
  simp only [atTuple,row,map_sum,map_mul,map_prod,eval₂Hom_C,eval₂Hom_X',
    transformed,matrixAt,Matrix.of_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_right_comm]
  rfl

theorem action_evaluation (g : IntegralGauge p d)
    (a : Coefficient d s t → PadicAlgCl p) (P : Ambient p (Coefficient d s t)) :
    atTuple p a (action p d s t g P) =
      atTuple p (transformed d s t a g.val) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [action,atTuple,eval₂Hom_C]
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,hP]
    rw [action,eval₂Hom_X',row_evaluation]
    simp only [atTuple,eval₂Hom_X']

theorem action_graded (g : IntegralGauge p d) {n : ℕ}
    {P : Ambient p (Coefficient d s t)} (h : P.IsHomogeneous n) :
    (action p d s t g P).IsHomogeneous n := by
  have hrow (x) : (row p d s t g x).IsHomogeneous 1 := by
    unfold row
    apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    exact isHomogeneous_C_mul_X _ _
  have hh := h.eval₂ C (row p d s t g) (isHomogeneous_C _) hrow
  rw [one_mul] at hh
  exact hh

theorem fixed_piece {P : Ambient p (Coefficient d s t)}
    (h : Fixed (action p d s t) P) (n : ℕ) :
    Fixed (action p d s t) (homogeneousComponent n P) := by
  intro g
  let f := action p d s t g
  have hc : ∀ j, homogeneousComponent n (f (homogeneousComponent j P)) =
      f (homogeneousComponent n (homogeneousComponent j P)) := by
    intro j
    have hj := homogeneousComponent_isHomogeneous j P
    have hg : (f (homogeneousComponent j P)).IsHomogeneous j := action_graded p d s t g hj
    rw [homogeneousComponent_of_mem hg,homogeneousComponent_of_mem hj]
    split <;> simp
  have he : ∑ j ∈ Finset.range (P.totalDegree+1), f (homogeneousComponent j P) = P := by
    rw [← map_sum,sum_homogeneousComponent]
    exact h g
  have hm := congrArg (homogeneousComponent (R := integers p) (σ := Coefficient d s t) n) he
  rw [map_sum] at hm
  simp only [hc,← map_sum,sum_homogeneousComponent] at hm
  exact hm

variable (a : Coefficient d s t → PadicAlgCl p)

/-- Power-reductivity for scalar invariant classes modulo the ideal of the orbit. -/
def ScalarLift : Prop :=
  ∀ (P : Ambient p (Coefficient d s t)) (c : PadicAlgCl p),
    (∀ g, IsGauge d g → atTuple p (transformed d s t a g) P = c) →
    ∃ (m : ℕ) (Q : Ambient p (Coefficient d s t)), 0 < m ∧
      Fixed (action p d s t) Q ∧ atTuple p a Q = c ^ m

end LeanK6.IntegralTensors.Orbit
