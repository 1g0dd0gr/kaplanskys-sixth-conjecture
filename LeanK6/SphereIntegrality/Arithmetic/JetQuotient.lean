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

public import LeanK6.SphereIntegrality.Arithmetic.JetPeriod

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Every parabolic class lifts to a deformation vanishing on the prescribed power. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Jet.PeriodClasses
open Module Prof Constituent Crossing Adjoint Cochain
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {τ : Γ →* End ℂ V} {s : Set Γ} {m : ℕ} (D : PeriodClasses τ s m)

theorem onto : Function.Surjective D.toClass := by
  rintro ⟨x,hx⟩
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := Cochain.rep (Adjoint.adj τ) w
  change Cochain.cls p ∈ Cochain.localKernel p.T _ at hx
  have sees : Cochain.Sees s (axes (fun _ : s => 1) (meridian s)) := by
    intro t ht
    refine ⟨⟨⟨t,ht⟩,0⟩,Multiplicative.ofAdd 1,1,1,one_ne_zero,?_⟩
    change 1 * meridian s ⟨t,ht⟩ (axis 0 ^ (1 : ℤ)) * (1 : Γ)⁻¹ = t ^ 1
    rw [zpow_one,meridian_axis,one_mul,inv_one,mul_one,pow_one]
  have loc := Cochain.local_zero p _ s sees hx
  let b (g : Γ) := (p.b g).val * τ g
  have db : Differential τ b := by
    intro g h
    dsimp only [b]
    rw [p.cross, map_mul]
    change ((p.b g).val + τ g * (p.b h).val * τ g⁻¹) * _ = _
    simp only [add_mul,mul_assoc]
    rw [← mul_assoc (τ g⁻¹),← map_mul τ g⁻¹ g,inv_mul_cancel,map_one,one_mul]
  have hp (t : s) : b (powers s m t) = 0 := by
    obtain ⟨l,hl,h⟩ := loc t t.property
    have he : p.T (t.val ^ m) = 1 := (map_pow _ _ _).trans
      (adj_power τ _ _ ((map_pow τ _ _).symm.trans (D.identity t)))
    unfold powers b
    rw [p.ramified_twist t m l hl he h]
    exact zero_mul _
  let B : Raw τ (powers s m) := ⟨b,db,hp⟩
  refine ⟨B,Subtype.ext ?_⟩
  have e : D.cycle B = w := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    change (p.b g).val * τ g * τ g⁻¹ = (p.b g).val
    rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  let q : Cochain.Z (adj τ) → Cochain.H1 (adj τ) := fun z => Submodule.Quotient.mk z
  exact congrArg q e

end Jet.PeriodClasses
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Restriction of continuous geometric deformations to the discrete
group, before passing to equivalence classes. The relators need not
generate the group or even be of finite order. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace Jet
open Module Prof
variable {I Γ Δ V : Type*} [Group Γ] [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l r : ℕ} [Fact l.Prime] [Fact r.Prime] (σ : ℂ ≃+* PadicAlgCl l)
  (ρ : Δ →* End ℂ V) (sp : Completion Γ →* Δ) (a : I → Γ)

abbrev restricted (ρ : Δ →* End ℂ V) (sp : Completion Γ →* Δ) :=
  (ρ.comp sp).comp (iota Γ)
abbrev up (sp : Completion Γ →* Δ) (a : I → Γ) (i : I) := sp (iota Γ (a i))

def pull : Smooth ρ (up sp a) σ →ₗ[ℂ] Raw (restricted ρ sp) a where
  toFun b := ⟨fun g => b.val.val (sp (iota Γ g)), by
    refine ⟨?_,b.val.property.2⟩
    intro g h
    simp only [map_mul]
    exact b.val.property.1 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dense_eq (cs : Continuous sp) (sur : Function.Surjective sp)
    (f g : Δ → End ℂ V)
    (cf : ∀ v, ∀ ℓ : Dual ℂ V, Continuous fun x => σ (ℓ (f x v)))
    (cg : ∀ v, ∀ ℓ : Dual ℂ V, Continuous fun x => σ (ℓ (g x v)))
    (eq : ∀ x, f (sp (iota Γ x)) = g (sp (iota Γ x))) :
    ∀ t, f t = g t := by
  intro t
  obtain ⟨u,rfl⟩ := sur t
  apply LinearMap.ext
  intro v
  exact dense_vectors σ (fun x => f (sp x) v) (fun x => g (sp x) v)
    (fun h => (cf v h).comp cs) (fun h => (cg v h).comp cs)
    (fun x => LinearMap.congr_fun (eq x) v) u

theorem bijective [Monoid.FG Γ] (cs : Continuous sp) (sur : Function.Surjective sp)
    (h : ResidueKernel r sp.ker) (hr : l.Coprime r) (c : Lisse σ ρ) :
    Function.Bijective (pull σ ρ sp a) := by
  constructor
  · intro b d eq
    exact Subtype.ext (Subtype.ext (funext (dense_eq σ sp cs sur b.val.val d.val.val
      b.property d.property (fun g => congrFun (congrArg Subtype.val eq) g))))
  intro b
  have C : Lisse σ (ρ.comp sp) := fun v f => (c v f).comp cs
  obtain ⟨B,D,E,L⟩ := profinite_derivative σ (ρ.comp sp) C _ rfl b.val b.property.1
  obtain ⟨T,dT,lT,eT⟩ := descend_differential σ ρ sp h hr B D L cs sur
  have u (g : Γ) : T (sp (iota Γ g)) = b.val g := (eT _).trans (E _)
  let t : Raw ρ (up sp a) := ⟨T,dT,fun i => (u _).trans (b.property.2 i)⟩
  exact ⟨⟨t,(smooth_iff ρ _ σ c t).mpr lT⟩,Subtype.ext (funext u)⟩

theorem inner (cs : Continuous sp) (sur : Function.Surjective sp)
    (c : Lisse σ ρ) (b : Smooth ρ (up sp a) σ) :
    pull σ ρ sp a b ∈ Inner (restricted ρ sp) a ↔ b.val ∈ Inner ρ (up sp a) := by
  constructor
  · rintro ⟨W,hW⟩
    refine ⟨W,dense_eq σ sp cs sur b.val.val _ b.property ?_ hW⟩
    intro v f
    simp only [LinearMap.sub_apply,End.mul_apply,map_sub]
    exact (c v (f.comp W)).sub (c (W v) f)
  rintro ⟨W,hW⟩
  exact ⟨W,fun g => hW _⟩

end Jet
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Dimension-preserving comparison of the first continuous deformation
space on a tame specialization with discrete parabolic cohomology of
the original representation.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace Jet
open Module Prof
variable {I Γ Δ V : Type*} [Group Γ] [Monoid.FG Γ] [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {l r : ℕ} [Fact l.Prime] [Fact r.Prime] (σ : ℂ ≃+* PadicAlgCl l)
  (ρ : Δ →* End ℂ V) (sp : Completion Γ →* Δ)
  {s : Set Γ} {m : ℕ} (D : PeriodClasses (restricted ρ sp) s m)

def trivial (a : I → Δ) : Submodule ℂ (Smooth ρ a σ) :=
  (Inner ρ a).comap (Smooth ρ a σ).subtype

abbrev Q {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Submodule ℂ E) := E ⧸ T

abbrev HOne (a : I → Δ) := Jet.Q (E := ↥(Smooth ρ a σ)) (Jet.trivial σ ρ a)

def restriction : Smooth ρ (up sp (powers s m)) σ →ₗ[ℂ] Parabolic (restricted ρ sp) s :=
  D.toClass.comp (pull σ ρ sp (powers s m))

variable (cs : Continuous sp) (sur : Function.Surjective sp)
    (h : ResidueKernel r sp.ker) (hr : l.Coprime r) (c : Lisse σ ρ)

omit [Monoid.FG Γ] in
include cs sur c in
theorem kernel :
    LinearMap.ker (restriction σ ρ sp D) = trivial σ ρ (up sp (powers s m)) := by
  apply Submodule.ext
  intro b
  rw [LinearMap.mem_ker,restriction,LinearMap.comp_apply,D.inner_iff]
  exact inner σ ρ sp _ cs sur c b

def comparison (D : PeriodClasses (restricted ρ sp) s m) (cs : Continuous sp) (sur : Function.Surjective sp)
    (h : ResidueKernel r sp.ker) (hr : l.Coprime r) (c : Lisse σ ρ) :
    HOne σ ρ (up sp (powers s m)) ≃ₗ[ℂ] Parabolic (restricted ρ sp) s :=
  (Submodule.quotEquivOfEq _ _ (kernel σ ρ sp D cs sur c).symm).trans
    ((restriction σ ρ sp D).quotKerEquivOfSurjective
      (D.onto.comp (bijective σ ρ sp _ cs sur h hr c).2))

include cs sur h hr c in
theorem dimension (D : PeriodClasses (restricted ρ sp) s m) :
    finrank ℂ (HOne σ ρ (up sp (powers s m))) =
      finrank ℂ (Parabolic (restricted ρ sp) s) :=
  (comparison σ ρ sp D cs sur h hr c).finrank_eq

end Jet
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
