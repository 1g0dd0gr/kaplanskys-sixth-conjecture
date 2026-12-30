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

public import LeanK6.SphereIntegrality.Arithmetic.NumberField
public import LeanK6.SphereIntegrality.Arithmetic.FlatTrace
public import LeanK6.SphereIntegrality.Arithmetic.PowerTraces
public import LeanK6.SphereIntegrality.Arithmetic.Adelic
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Simultaneous good auxiliary places for rigid irreducible characters

For each member of the finite family, rigidity makes its traces
algebraic. The number-field model then provides a basis in which all
the generators have algebraic entries. Only finitely many primes can
occur in the denominators of this finite list.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent.Extension
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 150000

theorem bound_algebraic (z : ℂ) (h : IsAlgebraic ℚ z) :
    ∃ n : ℕ, ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ σ : ℂ ≃+* PadicAlgCl p, ‖σ z‖ ≤ 1 := by
  obtain ⟨r,hr,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h).exists_integral_multiple
  refine ⟨r.natAbs,?_⟩
  intro p hp hn σ
  have hrd : ‖(r : PadicAlgCl p)‖ = 1 := by
    rw [← norm_natAbs,← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hr) hn))
  have hm : IsIntegral ℤ (σ (r • z)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ.toRingHom (by ext; simp) hi
  suffices hb : ‖σ (r • z)‖ ≤ 1 by
    rwa [zsmul_eq_mul,map_mul,map_intCast,norm_mul,hrd,one_mul] at hb
  let v := (PadicAlgCl.valued p).v
  have hv : v (σ (r • z)) ≤ 1 := (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hm.tower_top
  change ((v (σ (r • z)) : NNReal) : ℝ) ≤ 1
  exact_mod_cast hv

variable {Γ X V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {p : ℕ} [Fact p.Prime]

def IntegralSource (σ : ℂ ≃+* PadicAlgCl p) (τ : Γ →* End ℂ V) : Prop :=
  ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (r : ℝ),
    ∀ g i j, ‖σ (LinearMap.toMatrix b b (τ g) i j)‖ ≤ r

private theorem one_sum {I : Type*} (s : Finset I) (f : I → PadicAlgCl p)
    (h : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a) ih)

theorem one_place (σ : ℂ ≃+* PadicAlgCl p) (τ : Γ →* End ℂ V)
    (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Set Γ) (gen : Submonoid.closure a = ⊤)
    (test : ∀ t ∈ a, ∀ i j, ‖σ (LinearMap.toMatrix b b (τ t) i j)‖ ≤ 1) :
    IntegralSource σ τ := by
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp τ
  refine ⟨b,1,fun g => ?_⟩
  change ∀ i j, ‖σ (A g i j)‖ ≤ 1
  have hg : g ∈ Submonoid.closure a := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem t ht => exact test t ht
  | one =>
    intro i j
    rw [map_one, Matrix.one_apply]
    split <;> simp
  | mul g h _ _ u v =>
    intro i j
    rw [map_mul, Matrix.mul_apply, map_sum]
    apply one_sum
    intro k
    rw [map_mul, norm_mul]
    exact mul_le_one₀ (u i k) (norm_nonneg _) (v k j)

section
variable {G : Type} [Group G] [Monoid.FG G] [Nontrivial V]

theorem algebraic_basis (s : Set G) (τ : G →* End ℂ V) (i : Irreducible τ)
    (r : TorsionRigid τ s) (p : ∀ t ∈ s, IsOfFinOrder (τ t)) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g a c,
      IsAlgebraic ℚ (LinearMap.toMatrix b b (τ g) a c) := by
  letI : Group.FG G := Group.fg_iff_monoid_fg.mpr inferInstance
  obtain ⟨F,f,nf,ι,B,e,act,_,_⟩ :=
    LeanK6.SphereModel.number_field_of_algebraic_traces τ i (algebraic τ s r p)
  refine ⟨Basis.ofEquivFun e.symm, fun g a c => ?_⟩
  rw [LinearMap.toMatrix_apply, Basis.ofEquivFun_repr_apply, Basis.coe_ofEquivFun,
    LinearEquiv.symm_symm, act, LinearEquiv.symm_apply_apply, Matrix.mulVec_single_one]
  let j : F →ₐ[ℚ] ℂ := { ι with commutes' := ι.map_rat_algebraMap }
  exact IsAlgebraic.algHom j (Algebra.IsAlgebraic.isAlgebraic (B g a c))

theorem source_places [Finite X] (s : Set G) (ρ : X → G →* End ℂ V)
    (irr : ∀ x, Irreducible (ρ x)) (rigid : ∀ x, TorsionRigid (ρ x) s)
    (power : ∀ x, ∀ t ∈ s, IsOfFinOrder (ρ x t)) :
    ∃ n : ℕ, ∀ (l : ℕ) [Fact l.Prime], n < l →
      ∀ (φ : ℂ ≃+* PadicAlgCl l) x, IntegralSource φ (ρ x) := by
  obtain ⟨a,hg,hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  letI : Finite a := hf
  choose b h using fun x => algebraic_basis s (ρ x) (irr x) (rigid x) (power x)
  let I := X × a × Fin (finrank ℂ V) × Fin (finrank ℂ V)
  choose d hd using fun t : I =>
    bound_algebraic _ (h t.1 t.2.1.val t.2.2.1 t.2.2.2)
  letI : Fintype I := Fintype.ofFinite I
  refine ⟨Finset.univ.sup d, fun l _ lt φ x => one_place φ (ρ x) (b x) a hg ?_⟩
  intro g h i j
  exact hd (x,⟨g,h⟩,i,j) l (lt_of_le_of_lt (Finset.le_sup (f:=d) (Finset.mem_univ _)) lt) φ
end

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
