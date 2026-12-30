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

public import LeanK6.SphereIntegrality.Arithmetic.Derivative
public import LeanK6.SphereIntegrality.Arithmetic.Exhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The closed normal subgroup cutting out the ramification index. Its
stabilizer need not come from automorphisms of the discrete group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Constituent.Extension
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] {p : ℕ}
  [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
  (s : Set Γ) (m : ℕ)

def relations : Subgroup (Completion Γ) :=
  (Subgroup.normalClosure (Set.range (fun t : s => iota Γ (t.val^m)))).topologicalClosure

structure Preserves (A : MulAut (Completion Γ)) : Prop where
  cont : Continuous A
  inv : Continuous A.symm
  ram : ∀ g, A g ∈ relations s m ↔ g ∈ relations s m

theorem Preserves.pow {A : MulAut (Completion Γ)} (h : Preserves s m A)
    (n : ℕ) : Preserves s m (A^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨continuous_id,continuous_id,fun _ => Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨ih.cont.comp h.cont,h.inv.comp ih.inv,fun g => (ih.ram (A g)).trans (h.ram g)⟩

variable [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V) (c : Lisse σ ρ)

include c in
theorem closed_relations :
    (∀ t : s, ρ (iota Γ (t.val ^ m)) = 1) ↔ relations s m ≤ ρ.ker := by
  constructor
  · intro h
    have hc : IsClosed (ρ.ker : Set (Completion Γ)) := by
      have e : (ρ.ker : Set (Completion Γ)) =
          {g | matrixAt σ V (ρ g) = matrixAt σ V 1} :=
        Set.ext fun g => (matrixAt σ V).injective.eq_iff.symm
      rw [e]
      exact isClosed_eq ((lisse_iff σ ρ).mp c) continuous_const
    apply Subgroup.topologicalClosure_minimal _ _ hc
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t,rfl⟩
    exact h t
  · exact fun h t => h ((Subgroup.normalClosure _).le_topologicalClosure
      (Subgroup.subset_normalClosure ⟨t,rfl⟩))

variable (A : MulAut (Completion Γ))

def conjugate : Completion Γ →* End ℂ V := ρ.comp A.toMonoidHom
def moved : Γ →* End ℂ V := (conjugate ρ A).comp (iota Γ)

include c in
omit [FiniteDimensional ℂ V] in
theorem conjugate_lisse (h : Continuous A) : Lisse σ (conjugate ρ A) :=
  fun v l => (c v l).comp h

include c in
theorem moved_irr (h : Continuous A) (irr : Irreducible (ρ.comp (iota Γ))) :
    Irreducible (moved ρ A) := by
  intro U hu hn
  apply irr U _ hn
  intro g x hx
  have e := dense_stable σ (conjugate ρ A) (iota Γ) (conjugate_lisse σ ρ c A h) U hu
    (A.symm (iota Γ g)) (dense Γ _) x hx
  change ρ (A (A.symm (iota Γ g))) x ∈ U at e
  rw [MulEquiv.apply_symm_apply] at e
  exact e

include c in
theorem moved_power (h : Preserves s m A) (hp : ∀ t : s, ρ (iota Γ (t.val^m)) = 1) :
    ∀ t : s, moved ρ A (t.val^m) = 1 := by
  refine (closed_relations σ s m _ (conjugate_lisse σ ρ c A h.cont)).mpr ?_
  intro g hg
  exact (closed_relations σ s m ρ c).mp hp ((h.ram g).mpr hg)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
