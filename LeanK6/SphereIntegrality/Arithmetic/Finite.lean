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

public import LeanK6.SphereIntegrality.Arithmetic.Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Finiteness of rigid characters, independently of the companions step.
A power may be chosen separately for each peripheral element; it need
only be independent of the member of the family. No irreducibility,
semisimplicity, finite presentation or constructibility is required. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Set
variable {Γ K V X I : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]

def matrixFamily (b : Basis I K V) (τ : X → Γ →* Module.End K V) (x : X) :
    Γ →* Matrix I I K :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp (τ x)

def character (τ : Γ →* Module.End K V) : Γ → K :=
  fun g => LinearMap.trace K V (τ g)

variable [CharZero K] [IsAlgClosed K]
  (b : Basis I K V) (τ : X → Γ →* Module.End K V) (s : Set Γ)
  (power : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ ∀ x, τ x (t^m) = 1)
  (rigid : ∀ x, TorsionRigid (τ x) s)
include power rigid

theorem constant [Nonempty X] (A : Subalgebra K (X → K)) [IsDomain A]
    [Algebra.FiniteType K A] (h : Contains (matrixFamily b τ) A)
    (x y : X) : character (τ x) = character (τ y) := by
  letI : CharZero A := (evalAt A x).charZero
  let ρ := matrixFamily b τ
  let u := over ρ h
  have pow' : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ u (t^m) = 1 := by
    apply overPower ρ h
    intro t ht
    obtain ⟨m,hm,H⟩ := power t ht
    refine ⟨m,hm,fun z => ?_⟩
    change (LinearMap.toMatrixAlgEquiv b) (τ z (t^m)) = 1
    rw [H,map_one]
  funext g
  have alg : IsAlgebraic K (u g).trace := by
    by_contra hn
    obtain ⟨d,L,C,hn⟩ := regular _ hn
    have h1 : d 1 = 0 := by simpa only [map_one] using C 1
    apply hn
    apply Subtype.ext
    funext z
    let e := evalAt A z
    exact flatTrace b (τ z) s (rigid z) u pow' e (specialize ρ h z)
      (e.toAddMonoidHom.comp d) ((congrArg e h1).trans (map_zero e))
      (fun a c => show e (d (a*c)) = e (d a)*e c + e a*e (d c) from by
        rw [L,map_add,map_mul,map_mul]) g
  obtain ⟨a,ha⟩ := scalar _ alg
  have he (z : X) : character (τ z) g = a := by
    have val : evalAt A z (u g).trace = a := by rw [← ha]; rfl
    rw [character,LinearMap.trace_eq_matrix_trace K b]
    change ((u g).map (evalAt A z)).trace = a
    simpa only [Matrix.trace, Matrix.diag_apply,Matrix.map_apply,map_sum] using val
  exact (he x).trans (he y).symm

omit [Fintype I] [DecidableEq I] in
theorem finite [Monoid.FG Γ] [FiniteDimensional K V] :
    (range fun x => character (τ x)).Finite := by
  let c := finBasis K V
  obtain ⟨A,fg,h⟩ := coordinates (matrixFamily c τ) K
  apply finite_of_constant A
  intro t ht dom x y
  letI := ht.to_subtype
  letI := Algebra.FiniteType.of_surjective (restrict A t).rangeRestrict
    (restrict A t).rangeRestrict_surjective
  refine constant c (fun z : t => τ z.val) s ?_ (fun z => rigid z.val)
    (restrict A t).range (Contains.restrict _ t h) x y
  intro a ha
  obtain ⟨m,hm,H⟩ := power a ha
  exact ⟨m,hm,fun z => H z.val⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
