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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Section

/-! # Finiteness modulo tensor isomorphism from infinitesimal rigidity -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open LeanK6.IntegralTensors.Orbit

variable {S k : Type} [Fintype S] [Field k] (F : Rules S)
    (P : (GaugeIndex F.n → k) → Prop)

/-- Vanishing of degree two cohomology for the identity functor says
that these infinitesimal deformations are all scalar coboundaries. -/
def Infinitesimal : Prop :=
  ∀ {T : Type} (x : GaugeIndex F.n → T → k), (∀ y, P (fun i => x i y)) →
    ∀ y (D : Family.ring x →ₗ[k] k), DerivationRules (Family.atPoint x y) D →
      ∃ z, F.ScalarDirection (Family.atPoint x y) D (Family.coord x) z

abbrev Slice (p : F.Chart) := {g : GaugeIndex F.n → k // P g ∧ ∀ a, F.test p g a = 1}

theorem finite_slice [CharZero k] (hP : F.Infinitesimal P) (p : F.Chart) :
    Finite (F.Slice P p) := by
  let x : GaugeIndex F.n → F.Slice P p → k := fun i y => y.val i
  apply Family.finite x (fun _ _ he => Subtype.ext (funext he))
  intro y D hd
  obtain ⟨z,hz⟩ := hP x (fun y => y.property.1) y D hd
  apply F.normalized_zero hd _ z hz p
  intro a
  apply Family.ext
  intro u
  rw [map_test,map_one]
  exact u.property.2 a

theorem representatives [CharZero k] [IsAlgClosed k]
    (hg : ∀ g, P g → IsGauge F.n g)
    (hs : ∀ g, P g → ∀ z, P (F.scale z g)) (hP : F.Infinitesimal P) :
    ∃ (T : Type) (_ : Finite T) (r : T → GaugeIndex F.n → k),
      (∀ i, P (r i)) ∧ ∀ g, P g → ∃ i z, g = F.scale z (r i) := by
  let T := Σ p : F.Chart, F.Slice P p
  have h : ∀ p, Finite (F.Slice P p) := F.finite_slice P hP
  have ht : Finite T := by unfold T; infer_instance
  refine ⟨T,ht,fun i => i.2.val,fun i => i.2.property.1,fun g hpg => ?_⟩
  obtain ⟨p,z,hz⟩ := F.normalize g (hg g hpg)
  exact ⟨⟨p,F.scale z g,hs g hpg z,hz⟩,z⁻¹,(F.scale_inv z g).symm⟩

end LeanK6.Rigidity.Rules
