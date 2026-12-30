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

public import LeanK6.Rigidity.HarmonicForms.Sector
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Rotations
open MeasureTheory

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c d : W → X} {D E : W → ℝ}
    (R : Rotations ℝ c 4) (S : Rotations ℝ d 4) (g : Γ)

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

include R in
theorem transmit (k : Compatible d c g⁻¹ E D) {P : W → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y, y ∈ ball (0 : W) 4 → ∀ x ∈ ball (0 : W) 4, c y = g • d x → P x := by
  let B := {x | ¬ P x}
  have hb : volume B = 0 := ae_iff.mp h
  let V := {x | x ∈ ball (0 : W) 4 ∧ ∃ y ∈ ball (0 : W) 4, c y = g • d x}
  have ex (p : V) : ∃ (φ : W → W) (U : Set W), IsOpen U ∧ p.val ∈ U ∧
      DifferentiableOn ℝ φ U ∧ MapsTo φ U (ball 0 4) ∧ ∀ x ∈ U, d x = g⁻¹ • c (φ x) := by
    obtain ⟨y,hy,e⟩ := p.property.2
    obtain ⟨φ,U,oU,pU,_,df,m,eq,_⟩ := k p.val p.property.1 y hy (by rw [e,inv_smul_smul])
    exact ⟨φ,U,oU,pU,df,m,eq⟩
  choose φ U oU pU df m eq using ex
  have Lind : IsLindelof V := IsLindelof.of_coe
  obtain ⟨t,ht,cov⟩ := Lind.elim_countable_subcover U oU
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,pU _⟩)
  have := ht.to_subtype
  let image (p : t) (i : R.G) := (R.turn i ∘ φ p.val) '' (B ∩ U p.val)
  have z : volume (⋃ (p : t) (i : R.G), image p i) = 0 := by
    refine measure_iUnion_null fun p => measure_iUnion_null fun i => ?_
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _
      (measure_mono_null inter_subset_left hb)
    exact (R.turn i).differentiable.comp_differentiableOn ((df _).mono inter_subset_right)
  rw [ae_iff]
  refine measure_mono_null ?_ z
  intro y hy
  simp only [mem_ofPred_eq,not_forall] at hy
  obtain ⟨hy,x,hx,k,u⟩ := hy
  obtain ⟨p,hp,xp⟩ := mem_iUnion₂.mp (cov (show x ∈ V from ⟨hx,y,hy,k⟩))
  obtain ⟨i,hi⟩ := R.orbit _ (m p xp) y hy (by rw [k,eq p x xp,smul_inv_smul])
  exact mem_iUnion₂.mpr ⟨⟨p,hp⟩,i,x,⟨u,xp⟩,hi.symm⟩

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

