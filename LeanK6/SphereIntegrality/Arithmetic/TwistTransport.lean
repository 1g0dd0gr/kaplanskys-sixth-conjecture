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

public import LeanK6.SphereIntegrality.Arithmetic.FiniteTwist

@[expose] public section

/-! # Transporting unramified trace relations

A finite unramified twist relating two irreducible arithmetic systems
gives the same scalar trace relation for any matched systems. Density
of the sample points suffices. An irreducible geometric system has no
nontrivial unramified self twist.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
open Module Constituent.Extension Adjoint
set_option maxHeartbeats 950000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 155000

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (R T : G →* End ℂ V)
    (A : End ℂ V) (ne : A ≠ 0)
    (u : G → ℂ) (act : ∀ g, action R T g A = u g • A)
    (H : Subgroup G) (inv : A ∈ space R T H)

include ne act inv

theorem trivial_on (g : G) (hg : g ∈ H) : u g = 1 := by
  apply smul_left_injective ℂ ne
  dsimp only
  rw [← act,(geometric_iff R T H A).mp inv _ hg,one_smul]

theorem constant_on (g h : G) (hh : h ∈ H) : u (g*h) = u g := by
  apply smul_left_injective ℂ ne
  dsimp only
  rw [← act,← act,map_mul,mul_apply_eq_comp,(geometric_iff R T H A).mp inv _ hh]

omit ne act inv

theorem no_self (F : G →* End ℂ V) (δ : Γ →* G)
    (irr : Irreducible (F.comp δ)) (tr : ∀ g, character F g = u g * character F g)
    (unramified : ∀ g h, u (g*δ h) = u g) (g : G) : u g = 1 := by
  obtain ⟨P⟩ := Bridge.TraceMatrices.plate (F.comp δ) irr
  by_contra bad
  have zero : Adjoint.pairing ℂ V (F g) = 0 := by
    apply P.b.ext
    intro i
    rw [Adjoint.pairing_apply, ← P.hit, MonoidHom.comp_apply,← map_mul,LinearMap.zero_apply]
    have e := tr (g * δ (P.a i))
    rw [unramified] at e
    by_contra nz
    exact bad (mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm))
  have v : F g = 0 := (Adjoint.pairing_bijective (K:=ℂ) (W:=V)).injective
    (zero.trans (map_zero _).symm)
  have one : F g * F g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [v,zero_mul] at one
  exact zero_ne_one one

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)
    (F E : G →* End ℂ V) (X : Set G)

structure Data : Prop where
  dense : Dense X
  simple : Irreducible R
  det : (Set.range (detChar R)).Finite
  det' : (Set.range (detChar T)).Finite
  live : Lisse σ R
  live' : Lisse σ T
  cont : Lisse φ F
  cont' : Lisse φ E
  agree : ∀ x ∈ X, character R x = character F x
  agree' : ∀ x ∈ X, character T x = character E x

include ne in
theorem Data.transported (D : Data R T σ φ F E X)
    (a : ∀ g, ∃ c : ℂ, action R T g A = c • A) :
    ∃ v : G → ℂ, (∀ g, action R T g A = v g • A) ∧
      ∀ g, character F g = v g * character E g := by
  have bij := bijective R T D.simple A ne a
  choose v ev using a
  have fin := finite R T A bij v ev D.det D.det'
  have lc := continuous R T A v ev σ ne D.live D.live'
  have hc := change_place v σ φ fin lc
  refine ⟨v,ev,fun g => φ.injective ?_⟩
  rw [map_mul]
  have cls := isClosed_eq (continuous_trace φ F D.cont)
    (hc.mul (continuous_trace φ E D.cont'))
  refine closure_minimal ?_ cls (D.dense g)
  intro x hx
  change φ (character F x) = φ (v x) * φ (character E x)
  rw [← D.agree x hx,← D.agree' x hx,trace R T A bij v ev x,map_mul]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
end
