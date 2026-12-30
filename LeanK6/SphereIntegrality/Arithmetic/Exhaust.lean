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

public import LeanK6.SphereIntegrality.Arithmetic.AdelicLattice
public import LeanK6.SphereIntegrality.Arithmetic.Transfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Exhaustion of the finite set of Betti characters by companions and integrality at
every place under the comparison hypotheses.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent
variable {Γ : Type} [Group Γ] (s : Set Γ) (m : ℕ)
  (V : Type*) [AddCommGroup V] [Module ℂ V]

def collection : Set (Γ → ℂ) :=
  Set.range fun ρ : {ρ : Γ →* End ℂ V // Eligible s m ρ} => character ρ.val

def select (x : collection s m V) : Γ →* End ℂ V := x.property.choose.val

theorem select_eq (x : collection s m V) : character (select s m V x) = x.val :=
  x.property.choose_spec

theorem select_inj : Function.Injective (fun x => character (select s m V x)) := by
  intro x y he
  simp only [select_eq] at he
  exact Subtype.ext he

theorem select_eligible (x : collection s m V) : Eligible s m (select s m V x) :=
  x.property.choose.property

variable [FiniteDimensional ℂ V] [Monoid.FG Γ] (mp : 0 < m)
include mp in
theorem finite_collection : (collection s m V).Finite := by
  apply finite (fun ρ : {ρ : Γ →* End ℂ V // Eligible s m ρ} => ρ.val) s
  · intro t ht
    exact ⟨m,mp,fun ρ => ρ.property.power ⟨t,ht⟩⟩
  · exact fun ρ => ρ.property.rigid

/-- At each target place the companions hypothesis concerns one finite
list of systems with finite determinant. -/
def Transport : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p),
  (∀ x, (Set.range (Adjoint.detChar (select s m V x))).Finite) →
  Nonempty (Companions σ s m (select s m V))

variable [Nontrivial V] (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
  (gen : Subgroup.closure s = H) (ρ : Γ →* End ℂ V) (h : Eligible s m ρ)
include mp gen h
theorem exhaust {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (C : Companions σ s m (select s m V)) :
    ∃ b : ℝ, ∀ g, ‖σ (character ρ g)‖ ≤ b := by
  letI : Finite (collection s m V) := finite_collection s m V mp
  let f (x : collection s m V) : collection s m V :=
    ⟨character (C.target x),⟨⟨C.target x,C.eligible H gen mp x (select_eligible s m V x)⟩,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ e =>
    C.distinct (fun x => (select_eligible s m V x).irr) (select_inj s m V) (congrArg Subtype.val e)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj
    (⟨character ρ,⟨⟨ρ,h⟩,rfl⟩⟩ : collection s m V)
  rw [← show character (C.target x) = character ρ from congrArg Subtype.val hx]
  exact C.bound x

variable (det : ∀ x, (Set.range (Adjoint.detChar (select s m V x))).Finite)
  (input : Transport s m V)
include det input

theorem bounded_character : PowerBound ρ := by
  intro p hp σ g
  obtain ⟨C⟩ := input p σ det
  obtain ⟨b,hb⟩ := exhaust s m V mp H gen ρ h σ C
  exact ⟨b, fun n _ => hb (g^n)⟩

theorem projective_on_companions [Group.FG Γ] :
    Common.ProjectiveForm ρ :=
  (projective_iff_powerBound h.irr).mpr
    (bounded_character s m V mp H gen ρ h det input)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
