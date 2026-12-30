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

public import LeanK6.SphereIntegrality.Arithmetic.Fiber

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Irreducibility, separation, peripheral powers and parabolic rigidity of the companion
systems.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent Constituent.Extension
variable {Γ V X : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p : ℕ} [Fact p.Prime] {σ : ℂ ≃+* PadicAlgCl p}
  {s : Set Γ} {m : ℕ} {τ : X → Γ →* End ℂ V}

structure Eligible (s : Set Γ) (m : ℕ) (ρ : Γ →* End ℂ V) : Prop where
  irr : Irreducible ρ
  power : ∀ t : s, ρ (t.val^m) = 1
  rigid : TorsionRigid ρ s

namespace Companions
variable (C : Companions σ s m τ)
def target (x : X) : Γ →* End ℂ V := (C.θ x).comp C.D.δ

theorem bound (x : X) : ∃ b : ℝ, ∀ g, ‖σ (character (C.target x) g)‖ ≤ b := by
  obtain ⟨b,h⟩ := compact_bound σ (C.θ x) (C.cont x)
  exact ⟨b,fun g => h (C.D.δ g)⟩

theorem boundary (x : X) (t : s) :
    τ x (t.val^m) = 1 ↔ C.target x (t.val^m) = 1 := by
  rw [← C.source x]
  change C.ρ x (C.D.δ (t.val^m)) = 1 ↔ C.θ x (C.D.δ (t.val^m)) = 1
  exact local_power (C.ρ x) (C.θ x) (C.D.δ (t.val^m)) (C.D.F t)
    (C.D.normalize t) (C.matchAt.localFactor x t)

theorem cross (x y : X) (n : ℕ) (hn : 0 < n) (z : Fin (C.D.points n)) :
    C.D.cross (C.ρ x) (C.ρ y) (C.D.frob n z) =
    C.D.cross (C.θ x) (C.θ y) (C.D.frob n z) := by
  rw [GoodFiber.cross,GoodFiber.cross,C.matchAt.point x n hn z,C.matchAt.dual y n hn z]

theorem zero (x y : X) :
    finrank ℂ (HZero (τ x) (τ y)) = finrank ℂ (HZero (C.target x) (C.target y)) := by
  have eq := C.degreeZero x y
  rw [C.source x,C.source y] at eq
  exact eq

theorem one (x : X) (h : ∀ t : s, τ x (t.val^m) = 1) :
    finrank ℂ (Parabolic (τ x) s) = finrank ℂ (Parabolic (C.target x) s) := by
  have h' : ∀ t : s, C.ρ x (C.D.δ (t.val^m)) = 1 := by
    intro t; rw [← MonoidHom.comp_apply,C.source x,h]
  obtain ⟨A,l,hl⟩ := C.left.adj x h'
  obtain ⟨B,r,hr⟩ := C.right.adj x (fun t => (C.boundary x t).mp (h t))
  rw [C.source x] at hl
  refine hl.symm.trans ((A.count_low B C.D.pos C.D.small ?_ 1 le_rfl).trans hr)
  intro n hn
  rw [l n hn,r n hn,GoodFiber.counts,GoodFiber.counts]
  exact congrArg (_ * ·) (Finset.sum_congr rfl (fun z _ =>
    congrArg (·-1) (C.cross x x n hn z)))

variable [Nontrivial V]

theorem irreducible (x : X) (h : Irreducible (τ x)) : Irreducible (C.target x) :=
  irreducible_of_one _ ((C.zero x x).symm.trans (hzero_one _ h))
    (dense_semi σ _ C.D.δ (C.cont x) C.D.G C.D.into C.D.dense (C.pure x))

theorem distinct (h : ∀ x, Irreducible (τ x))
    (inj : Function.Injective (fun x => character (τ x))) :
    Function.Injective (fun x => character (C.target x)) := by
  intro x y eq
  by_contra ne
  have hd := (hzero_eq_zero _ _ (h x) (h y)).mpr (fun e => ne (inj e))
  rw [C.zero x y] at hd
  exact (hzero_eq_zero _ _ (C.irreducible x (h x)) (C.irreducible y (h y))).mp hd eq

theorem eligible [Monoid.FG Γ] (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : Subgroup.closure s = H) (mp : 0 < m)
    (x : X) (h : Eligible s m (τ x)) : Eligible s m (C.target x) := by
  have hp : ∀ t : s, C.target x (t.val^m) = 1 := fun t => (C.boundary x t).mp (h.power t)
  refine ⟨C.irreducible x h.irr,hp,?_⟩
  rw [← weight_one _ _ H gen (peripheral _ _ (fun _ => m) (fun _ => mp) hp),
    ← C.one x h.power]
  exact (weight_one _ _ H gen (peripheral _ _ (fun _ => m) (fun _ => mp) h.power)).mpr h.rigid

end Companions
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
