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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Foot
public import LeanK6.SphereIntegrality.ComplexAnalysis.AlgebraicConditions

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}
namespace Data
variable {D : Data A}

variable [FiniteDimensional ℂ E]

def test (D : Data A) (x : E) (u : FormSpace E) :=
  D.equation (x,u D.v) = 0 ∧ ∀ j,
    let w := finBasis ℂ E j
    fit D.n (A.purePowers D.v x) (A.mixed D.v (A.eval w) x) (u D.v) = D.det x * u w

theorem test_iff (m : x ∈ D.good) (u : FormSpace E) : D.test x u ↔ u ∈ A.support x := by
  rw [test,equation_iff m,support_mem]
  constructor
  · rintro ⟨⟨i,l⟩,d⟩
    refine ⟨i,ContinuousLinearMap.coe_injective ?_⟩
    apply (finBasis ℂ E).ext
    intro j
    have e := d j
    dsimp only at e
    rw [← l,recover m] at e
    exact mul_left_cancel₀ m.2 e
  rintro ⟨i,rfl⟩
  exact ⟨⟨i,rfl⟩,fun _ => recover m _ i⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {z : F}
    {a : F → FormSpace E} {y : F → E}

theorem test_decided (m : y z ∈ D.U) (c : Hol y z) (h : Hol a z) :
    Decided (fun s => D.test (y s) (a s)) z := by
  have r := h.apply (Hol.const D.v)
  apply Decided.and
  · exact ((hol_equation m (a z D.v)).comp_of_eq (c.prod r) rfl).decide_zero
  apply Decided.all
  intro j
  let w := finBasis ℂ E j
  have k (n) : Hol (fun s => A.purePowers D.v (y s) n) z :=
    (hol_pure D.hol (D.sub m) _ n).comp c
  have l (n) : Hol (fun s => A.mixed D.v (A.eval w) (y s) n) z :=
    (hol_mixed D.hol (D.sub m) _ _ n).comp c
  exact (hol_fit k l r _).decide_eq (((D.hol_det m).comp c).mul (h.apply (Hol.const w)))

namespace Cylinder
variable {Z : D.Cylinder p}

def num (Z : D.Cylinder p) (x : E) (w : FormSpace E) := Z.numerator (foot x) (w D.v)

theorem hol_num (m : y z ∈ ball p Z.δ) (c : Hol y z) (h : Hol a z) :
    Hol (fun s => Z.num (y s) (a s)) z := by
  have r := (foot_hol _).comp c
  have d := foot_domain m
  have t := ((shift_hol Z.v _).comp r)
  have l (n) : Hol (fun s => A.purePowers D.v (Z.q (foot (y s))) n) z :=
    (hol_pure D.hol (D.sub (inside_domain d).1) _ _).comp (f := Z.q ∘ foot ∘ y) (x := z) t
  exact hol_fit l (fun j => (hol_extension d j).comp (f := foot ∘ y) (x := z) r) (h.apply (Hol.const D.v)) _

omit [FiniteDimensional ℂ E] in
theorem eq_num (m : x ∈ D.good) (Z : D.Cylinder p) (w : FormSpace E) :
    D.det x * Z.H₀ x w = Z.num x w := by
  change D.det x * (Z.numerator (foot x) (w D.v) / D.det (Z.q (foot x))) = _
  rw [show Z.q (foot x) = x from shift_zero _ _,mul_div_cancel₀ _ m.2]
  rfl

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
