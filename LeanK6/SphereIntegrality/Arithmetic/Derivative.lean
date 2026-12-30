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

public import LeanK6.SphereIntegrality.Arithmetic.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Profinite continuation of infinitesimal deformations and matrix identities by the
universal property applied to the full triangular extension.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] {p : ℕ}
  [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem dense_vectors (f g : Completion Γ → V)
    (cf : ∀ l : Dual ℂ V, Continuous fun t => σ (l (f t)))
    (cg : ∀ l : Dual ℂ V, Continuous fun t => σ (l (g t)))
    (h : ∀ a, f (iota Γ a) = g (iota Γ a)) (t : Completion Γ) : f t = g t := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  apply σ.injective
  exact (dense Γ).induction_on t (isClosed_eq (cf l) (cg l))
    (fun a => congrArg (fun v => σ (l v)) (h a))

variable [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V)
  (c : Lisse σ ρ) (τ : Γ →* End ℂ V) (eq : ρ.comp (iota Γ) = τ)
  (b : Γ → End ℂ V) (db : Differential τ b)

include c eq in
theorem profinite_derivative [Monoid.FG Γ] (db : Differential τ b) :
    ∃ (B : Completion Γ → End ℂ V) (dB : Differential ρ B),
      (∀ a, B (iota Γ a) = b a) ∧ Lisse σ (block ρ B dB) := by
  have h : IntegralSource σ (block τ b db) :=
    block_source σ ρ c τ eq b db
  obtain ⟨R,cr,er⟩ := extend_source σ (block τ b db) h
  let B (t : Completion Γ) := (LinearMap.fst ℂ V V).comp ((R t).comp (LinearMap.inr ℂ V V))
  have eqR (a : Γ) : R (iota Γ a) = block τ b db a := DFunLike.congr_fun er a
  have eqρ (a : Γ) : ρ (iota Γ a) = τ a := DFunLike.congr_fun eq a
  have f (t : Completion Γ) (x : V) : (R t (x,0)).1 = ρ t x := by
    refine dense_vectors σ (fun t => (R t (x,0)).1) (fun t => ρ t x)
      (fun l => cr (x,0) (l.comp (LinearMap.fst ℂ V V))) (c x) ?_ t
    intro a
    rw [eqR,eqρ,block_apply,map_zero,add_zero]
  have s (t : Completion Γ) (x y : V) : (R t (x,y)).2 = ρ t y := by
    refine dense_vectors σ (fun t => (R t (x,y)).2) (fun t => ρ t y)
      (fun l => cr (x,y) (l.comp (LinearMap.snd ℂ V V))) (c y) ?_ t
    intro a
    rw [eqR,eqρ,block_apply]
  have form (t : Completion Γ) (x y : V) : R t (x,y) = (ρ t x + B t y,ρ t y) := by
    refine Prod.ext ?_ (s t x y)
    have d : (x,y) = (x,(0 : V)) + (0,y) := by simp
    rw [d,map_add,Prod.fst_add,f]
    rfl
  have dB : Differential ρ B := by
    intro g k
    apply LinearMap.ext
    intro v
    have e : R (g*k) (0,v) = R g (R k (0,v)) := by rw [map_mul,End.mul_apply]
    rw [form,form,form,map_zero,map_zero,zero_add,zero_add] at e
    exact (congrArg Prod.fst e).trans (add_comm _ _)
  have e : block ρ B dB = R := by
    apply MonoidHom.ext
    intro t
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact (form t x y).symm
  refine ⟨B,dB,?_,e.symm ▸ cr⟩
  intro a
  apply LinearMap.ext
  intro y
  change (R (iota Γ a) (0,y)).1 = b a y
  rw [eqR,block_apply,map_zero,zero_add]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
