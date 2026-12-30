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

public import LeanK6.SphereIntegrality.Arithmetic.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The determinant-one intertwiner acts through the full procyclic group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent.Extension Prof
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : G →* End ℂ V)

def normalizers : Subgroup (MulAut G × (End ℂ V)ˣ) where
  carrier := {z | ∀ g, z.2.val * ρ g = ρ (z.1 g) * z.2.val}
  one_mem' := by intro g; exact (one_mul (ρ g)).trans (mul_one _).symm
  mul_mem' := by
    rintro ⟨A,U⟩ ⟨B,W⟩ ha hb g
    change ∀ g, U.val * ρ g = ρ (A g) * U.val at ha
    change ∀ g, W.val * ρ g = ρ (B g) * W.val at hb
    change U.val * W.val * ρ g = ρ (A (B g)) * (U.val * W.val)
    rw [mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  inv_mem' := by
    rintro ⟨A,U⟩ ha g
    change ∀ g, U.val * ρ g = ρ (A g) * U.val at ha
    change (U⁻¹).val * ρ g = ρ (A.symm g) * (U⁻¹).val
    have he := ha (A.symm g)
    rw [MulEquiv.apply_symm_apply] at he
    rw [← mul_one (ρ g),← U.mul_inv,← mul_assoc (ρ g),← he,← mul_assoc,
      ← mul_assoc,U.inv_mul,one_mul]

theorem normalizer_zpow (A : MulAut G) (U : (End ℂ V)ˣ)
    (e : ∀ g v, U.val (ρ g v) = ρ (A g) (U.val v)) (n : ℤ) (g : G) (v : V) :
    (U ^ n).val (ρ g v) = ρ ((A ^ n) g) ((U ^ n).val v) := by
  have mem : (A,U) ∈ normalizers ρ := fun g => LinearMap.ext (e g)
  have eq : (A,U)^n = (A^n,U^n) := Prod.ext
    (map_zpow (MonoidHom.fst _ _) (A,U) n) (map_zpow (MonoidHom.snd _ _) (A,U) n)
  have he := (normalizers ρ).zpow_mem mem n
  rw [eq] at he
  exact LinearMap.congr_fun (he g) v

abbrev Cyclic := Multiplicative ℤ
abbrev Hat := Completion Cyclic
def steps (U : (End ℂ V)ˣ) : Cyclic →* End ℂ V :=
  (Units.coeHom _).comp (zpowersHom _ U)

theorem step_det (U : (End ℂ V)ˣ) (d : LinearMap.det U.val = 1) (n : Cyclic) :
    LinearMap.det (steps U n) = 1 := by
  have he : Units.map (LinearMap.det (A:=ℂ) (M:=V)) U = 1 := Units.ext d
  change LinearMap.det (U ^ n.toAdd).val = 1
  rw [← Units.coe_map,map_zpow,he,one_zpow,Units.val_one]

variable [FiniteDimensional ℂ V] [Nontrivial V] [TopologicalSpace G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem procyclic (c : Lisse σ ρ) (irr : Irreducible ρ) (A : MulAut G)
    (U : (End ℂ V)ˣ) (d : LinearMap.det U.val = 1)
    (e : ∀ g v, U.val (ρ g v) = ρ (A g) (U.val v)) :
    ∃ R : Hat →* End ℂ V, Lisse σ R ∧ R.comp (iota Cyclic) = steps U := by
  apply extend_source σ
  let b := finBasis ℂ V
  let I := Fin (finrank ℂ V)
  have pos := small_line σ U.val d
  have dn := step_det U d (Multiplicative.ofAdd (-1))
  change LinearMap.det (U ^ (-1 : ℤ)).val = 1 at dn
  rw [zpow_neg_one] at dn
  have en : ∀ g v, (U⁻¹).val (ρ g v) = ρ (A⁻¹ g) ((U⁻¹).val v) := by
    simpa only [zpow_neg_one] using normalizer_zpow ρ A U e (-1)
  obtain ⟨a,ha,la⟩ := pos
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  obtain ⟨a',ha',la'⟩ := small_line σ (U⁻¹).val dn
  obtain ⟨w,hw⟩ := ha'.exists_hasEigenvector
  choose d₁ h₁ using fun t : I × I =>
    normalizer_bound σ ρ c irr A U.val e hv la (b.coord t.1) (b t.2)
  choose d₂ h₂ using fun t : I × I =>
    normalizer_bound σ ρ c irr A⁻¹ (U⁻¹).val en hw la' (b.coord t.1) (b t.2)
  obtain ⟨P,hP⟩ := (Set.finite_range d₁).bddAbove
  obtain ⟨Q,hQ⟩ := (Set.finite_range d₂).bddAbove
  refine ⟨b, max P Q, fun n i j => ?_⟩
  rw [LinearMap.toMatrix_apply]
  change ‖σ (b.coord i ((U ^ n.toAdd).val (b j)))‖ ≤ _
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n.toAdd
  · rw [hm, zpow_natCast, Units.val_pow_eq_pow_val]
    exact ((h₁ (i,j) m).trans (hP (Set.mem_range_self _))).trans (le_max_left _ _)
  · rw [hm, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact ((h₂ (i,j) m).trans (hQ (Set.mem_range_self _))).trans (le_max_right _ _)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
