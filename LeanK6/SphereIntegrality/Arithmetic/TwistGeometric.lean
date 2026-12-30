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

public import LeanK6.SphereIntegrality.Arithmetic.TwistTransport

@[expose] public section

/-! # Geometric irreducibility and separation from character tests

In the geometric commutant, an arithmetic eigenvector of trace zero
would give a nontrivial unramified self twist. This is incompatible
with geometric irreducibility of the matched system. The same method
with arbitrary intertwiners gives separation of geometric characters.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
open Module Constituent Constituent.Extension
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 155000

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (R T : G →* End ℂ V)

theorem dim_one (r : Irreducible R) (t : Irreducible T) (ne : HZero R T ≠ ⊥) :
    finrank ℂ (HZero R T) = 1 := by
  obtain ⟨A,hA,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let e := LinearEquiv.ofBijective A (equivariant_bijective r t A nz hA)
  have eq : HZero R T = Submodule.span ℂ {A} := by
    refine le_antisymm ?_ (by rw [Submodule.span_singleton_le_iff_mem]; exact hA)
    intro B hB
    have comm (g) (x) :
        (e.symm.toLinearMap.comp B) (R g x) = R g ((e.symm.toLinearMap.comp B) x) := by
      apply e.injective
      change e (e.symm (B (R g x))) = A (R g (e.symm (B x)))
      rw [e.apply_symm_apply,hB g x,hA]
      change T g (B x) = T g (e (e.symm (B x)))
      rw [e.apply_symm_apply]
    obtain ⟨z,hz⟩ := schur_scalar r _ comm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z,LinearMap.ext fun x => ?_⟩
    have a : e.symm (B x) = z • x := LinearMap.congr_fun hz x
    change z • e x = B x
    rw [← map_smul,← a,e.apply_symm_apply]
  rw [eq,finrank_span_singleton nz]

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)
    (F E : G →* End ℂ V) (X : Set G) (H : Subgroup G) [H.Normal]
    (abelian : ∀ x y : G, (y*x)⁻¹*(x*y) ∈ H)
    (δ : Γ →* G) (into : ∀ x, δ x ∈ H)
include abelian into

theorem Data.geometric_equal (D : Data R T σ φ F E X)
    (ne : space R T H ≠ ⊥) : character (F.comp δ) = character (E.comp δ) := by
  obtain ⟨A,hA,nz,eig⟩ := eigen R T H abelian _ (space_stable R T H) le_rfl ne
  obtain ⟨u,a,tr⟩ := D.transported R T A nz σ φ F E X eig
  funext g
  change character F (δ g) = character E (δ g)
  rw [tr,trivial_on R T A nz u a H hA (δ g) (into g),one_mul]

theorem Data.geometric_scalar (D : Data R R σ φ F F X)
    (irr : Irreducible (F.comp δ)) : finrank ℂ (space R R H) = 1 := by
  let U := space R R H ⊓ LinearMap.ker (LinearMap.trace ℂ V)
  have zero : U = ⊥ := by
    by_contra ne
    obtain ⟨A,hA,nz,eig⟩ :=
      eigen R R H abelian U (traceless_stable R H) inf_le_left ne
    obtain ⟨u,a,tr⟩ := D.transported R R A nz σ φ F F X eig
    have hu := no_self u F δ irr tr
      (fun g x => constant_on R R A nz u a H hA.1 g _ (into x))
    have comm (g) (x) : A (R g x) = R g (A x) := by
      have mem : A ∈ space R R ⊤ := by
        rw [geometric_iff]
        intro z _
        rw [a,hu,one_smul]
      exact mem ⟨g,Subgroup.mem_top g⟩ x
    obtain ⟨z,hz⟩ := schur_scalar D.simple A comm
    have t : LinearMap.trace ℂ V A = 0 := hA.2
    rw [hz,map_smul,LinearMap.trace_one,smul_eq_mul] at t
    have t' := (mul_eq_zero.mp t).resolve_right (Nat.cast_ne_zero.mpr finrank_pos.ne')
    exact nz (by rw [hz,t',zero_smul])
  have eq : space R R H = Submodule.span ℂ {(1 : End ℂ V)} := by
    apply le_antisymm _ (scalar_le _)
    intro A hA
    let z := LinearMap.trace ℂ V A / (finrank ℂ V : ℂ)
    have sub : z • (1 : End ℂ V) ∈ space R R H :=
      (space R R H).smul_mem _ (fun _ _ => rfl)
    have mem : A - z • 1 ∈ U := by
      refine ⟨(space R R H).sub_mem hA sub,?_⟩
      change LinearMap.trace ℂ V (A - z • 1) = 0
      rw [map_sub,map_smul,LinearMap.trace_one,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')).symm
    rw [zero,Submodule.mem_bot,sub_eq_zero] at mem
    exact Submodule.mem_span_singleton.mpr ⟨z,mem.symm⟩
  rw [eq,finrank_span_singleton one_ne_zero]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
end
