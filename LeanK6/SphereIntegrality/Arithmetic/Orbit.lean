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

public import LeanK6.SphereIntegrality.Arithmetic.TransportRigidity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Profinite action on the finite set of eligible Betti characters with an exponent
common to the family.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Constituent.Extension
variable {Γ : Type} {V X : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] {p : ℕ}
  [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
  (s : Set Γ) (m : ℕ) (hm : 0 < m)

theorem extend_irred (ρ : Completion Γ →* End ℂ V)
    (h : Irreducible (ρ.comp (iota Γ))) : Irreducible ρ :=
  fun U hu => h U (fun g => hu (iota Γ g))

variable [FiniteDimensional ℂ V]
  (ρ : X → Completion Γ →* End ℂ V)
  (c : ∀ x, Lisse σ (ρ x)) (A : MulAut (Completion Γ)) (h : Preserves s m A)
  (hp : ∀ x, Eligible s m ((ρ x).comp (iota Γ)))

include c h in
theorem equal_on_completion (x : X) (a b : ℕ)
    (eq : character (moved (ρ x) (A^a)) = character (moved (ρ x) (A^b))) :
    ∀ g, character (ρ x) ((A^a) g) = character (ρ x) ((A^b) g) := by
  have h₁ := (continuous_trace σ (ρ x) (c x)).comp ((h.pow s m a).cont)
  have h₂ := (continuous_trace σ (ρ x) (c x)).comp ((h.pow s m b).cont)
  have e := (dense Γ).equalizer h₁ h₂ (funext fun g => congrArg σ (congrFun eq g))
  exact fun g => σ.injective (congrFun e g)

include hm c h hp
variable [Monoid.FG Γ] [Finite X]

theorem returns :
    ∃ n : ℕ, 0 < n ∧ ∀ x g, character (ρ x) ((A^n) g) = character (ρ x) g := by
  letI : Finite (collection s m V) := finite_collection s m V hm
  let f (n : ℕ) (x : X) : collection s m V :=
    ⟨character (moved (ρ x) (A^n)),⟨⟨_,moved_eligible σ s m hm (ρ x) (c x)
      (A^n) (h.pow s m n) (hp x)⟩,rfl⟩⟩
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  refine ⟨b-a,Nat.sub_pos_of_lt lt,fun x g => ?_⟩
  obtain ⟨t,rfl⟩ := (A^a).surjective g
  rw [← MulAut.mul_apply,pow_sub_mul_pow _ lt.le]
  exact equal_on_completion σ s m ρ c A h x b a
    (congrArg Subtype.val (congrFun e.symm x)) t

theorem intertwined [Nontrivial V] :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ∃ U : V ≃ₗ[ℂ] V, ∀ g v, U (ρ x g v) = ρ x ((A^n) g) (U v) := by
  obtain ⟨n,hn,e⟩ := returns σ s m hm ρ c A h hp
  refine ⟨n,hn,fun x => ?_⟩
  apply same_character (ρ x) (conjugate (ρ x) (A^n)) (extend_irred (ρ x) (hp x).irr)
  · exact extend_irred _ (moved_irr σ _ (c x) _ (h.pow s m n).cont (hp x).irr)
  · exact fun g => (e x g).symm

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
