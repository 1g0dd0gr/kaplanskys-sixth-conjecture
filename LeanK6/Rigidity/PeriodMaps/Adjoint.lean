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

public import LeanK6.Rigidity.PeriodMaps.Cochain
public import LeanK6.Rigidity.PeriodMaps.Rigidity
public import LeanK6.Rigidity.PeriodMaps.Monodromy
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The coefficient system End₀(W) and its determinant (§4.6)

A split subrepresentation determines the action on endomorphisms, its contragredient,
the trace-zero summand and the retraction from the dual of the ambient endomorphism
space.
-/

noncomputable section
namespace LeanK6.PeriodMaps

variable {K G W V D : Type*} [Field K] [Group G]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

namespace Summand

variable {σ : G →* Module.End K W} {ρ : G →* Module.End K V}
    {τ : G →* Module.End K D}

def trans (s : Summand σ ρ) (t : Summand ρ τ) : Summand σ τ where
  i := t.i.comp s.i
  π := s.π.comp t.π
  retract x := by simp only [LinearMap.comp_apply, t.retract, s.retract]
  incl g x := by simp only [LinearMap.comp_apply, s.incl, t.incl]
  proj g x := by simp only [LinearMap.comp_apply, t.proj, s.proj]

theorem power (s : Summand σ ρ) (g : G) (r : ℕ) (h : ρ g ^ r = 1) :
    σ g ^ r = 1 := by
  apply LinearMap.ext
  intro x
  rw [← map_pow, ← s.retract (σ (g^r) x), s.incl, map_pow, h, one_apply_eq_self,
    s.retract, one_apply_eq_self]

end Summand

namespace Adjoint

open LinearMap

variable (σ : G →* Module.End K W)

def detChar : G →* Kˣ := (LinearMap.det.comp σ).toHomUnits

/-- Torsion of each of a finite number of generators suffices; the
ambient action need not have finite image. -/
theorem finite_det {ρ : G →* Module.End K V} (s : Summand σ ρ)
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)]
    (f : Finset G) (gen : Subgroup.closure (f : Set G) = H)
    (tors : ∀ t ∈ f, IsOfFinOrder (ρ t)) :
    (Set.range (detChar σ)).Finite := by
  let r := ∏ t ∈ f, orderOf (ρ t)
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => (tors t ht).orderOf_pos.ne'
  apply finite_character H (detChar σ) f gen r hr
  intro t ht
  have ord : orderOf (ρ t) ∣ r := Finset.dvd_prod_of_mem _ ht
  have h := s.power t r (orderOf_dvd_iff_pow_eq_one.mp ord)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change LinearMap.det (σ t) ^ r = 1
  rw [← map_pow, h, map_one]

def conjAction : G →* Module.End K (Module.End K W) where
  toFun g :=
    { toFun := fun A => σ g * A * σ g⁻¹
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro A
    change σ 1 * A * σ (1:G)⁻¹ = A
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    change σ (g*h) * A * σ (g*h)⁻¹ = σ g * (σ h * A * σ h⁻¹) * σ g⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc]

theorem conj_apply (g : G) (A : Module.End K W) :
    conjAction σ g A = σ g * A * σ g⁻¹ := rfl

theorem trace_conj (g : G) (A : Module.End K W) :
    trace K W (conjAction σ g A) = trace K W A := by
  rw [conj_apply, trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

def dualAction : G →* Module.End K (Module.Dual K W) where
  toFun g := (σ g⁻¹).dualMap
  map_one' := by
    ext φ x
    change φ (σ (1:G)⁻¹ x) = φ x
    simp
  map_mul' g h := by
    ext φ x
    change φ (σ (g*h)⁻¹ x) = φ (σ h⁻¹ (σ g⁻¹ x))
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

def pairing (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Module.End K W →ₗ[K] Module.Dual K (Module.End K W) where
  toFun A := (trace K W).comp (mulLeft K A)
  map_add' _ _ := by ext B; simp [add_mul]
  map_smul' _ _ := by ext B; simp

theorem pairing_apply (A B : Module.End K W) :
    pairing K W A B = trace K W (A*B) := rfl

variable [FiniteDimensional K W]

theorem pairing_bijective : Function.Bijective (pairing K W) := by
  have h : Function.Injective (pairing K W) := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    apply LinearMap.ext
    intro v
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ℓ
    have he := LinearMap.congr_fun hA (ℓ.smulRight v)
    have hm : A * ℓ.smulRight v = ℓ.smulRight (A v) := by
      ext w
      simp only [mul_apply_eq_comp, smulRight_apply, map_smul]
    rw [pairing_apply, hm, trace_smulRight] at he
    exact he
  exact ⟨h,(injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp h⟩

def traceDual (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] : Module.End K W ≃ₗ[K] Module.Dual K (Module.End K W) :=
  LinearEquiv.ofBijective _ pairing_bijective

theorem equivariance (g : G) (A : Module.End K W) :
    traceDual K W (conjAction σ g A) = dualAction (conjAction σ) g (traceDual K W A) := by
  apply LinearMap.ext
  intro B
  change trace K W ((σ g * A * σ g⁻¹) * B) = trace K W (A * (σ g⁻¹ * B * σ (g⁻¹)⁻¹))
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

def dualSplit : Summand (conjAction σ) (dualAction (conjAction σ)) where
  i := (traceDual K W).toLinearMap
  π := (traceDual K W).symm.toLinearMap
  retract := (traceDual K W).symm_apply_apply
  incl := equivariance σ
  proj g ℓ := by
    apply (traceDual K W).injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, equivariance]


variable [CharZero K] [Nontrivial W]

abbrev traceZero (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :=
  LinearMap.ker (trace K W)

def adj : G →* Module.End K (traceZero K W) where
  toFun g := (conjAction σ g).restrict (p := traceZero K W) (q := traceZero K W)
    (by intro A hA; exact (trace_conj σ g A).trans (mem_ker.mp hA))
  map_one' := by
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    exact LinearMap.congr_fun (map_one (conjAction σ)) A
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    exact LinearMap.congr_fun (map_mul (conjAction σ) g h) A

def removeTrace (K W : Type*) [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Nontrivial W] :
    Module.End K W →ₗ[K] traceZero K W := by
  let F := (LinearMap.id : Module.End K (Module.End K W)) -
    (trace K W).smulRight ((Module.finrank K W : K)⁻¹ • (1 : Module.End K W))
  refine F.codRestrict _ ?_
  intro A
  have hd : (Module.finrank K W : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply mem_ker.mpr
  change trace K W (A - trace K W A • (Module.finrank K W : K)⁻¹ • (1 : Module.End K W)) = 0
  rw [map_sub, map_smul, map_smul, trace_one, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd,
    mul_one, sub_self]

def traceSplit : Summand (adj σ) (conjAction σ) where
  i := (traceZero K W).subtype
  π := removeTrace K W
  retract A := by
    apply Subtype.ext
    change A.val - trace K W A.val • (Module.finrank K W : K)⁻¹ • 1 = A.val
    rw [mem_ker.mp A.property, zero_smul, sub_zero]
  incl _ _ := rfl
  proj g A := by
    apply Subtype.ext
    change conjAction σ g A - trace K W (conjAction σ g A) • (Module.finrank K W : K)⁻¹ • 1 =
      conjAction σ g (A - trace K W A • (Module.finrank K W : K)⁻¹ • 1)
    rw [trace_conj, map_sub, map_smul, map_smul, conj_apply σ g 1,
      mul_one, ← map_mul, mul_inv_cancel, map_one]

omit [FiniteDimensional K W] [Nontrivial W] [CharZero K] in
theorem conj_power (g : G) (r : ℕ) (h : σ g ^ r = 1) :
    conjAction σ g ^ r = 1 := by
  rw [← map_pow]
  apply LinearMap.ext
  intro A
  rw [← map_pow] at h
  have hh : σ (g^r)⁻¹ = 1 := by
    rw [← one_mul (σ (g^r)⁻¹), ← h, ← map_mul, mul_inv_cancel, map_one, h]
  rw [conj_apply, hh,h,one_mul,mul_one,one_apply_eq_self]

theorem adj_power (g : G) (r : ℕ) (h : σ g ^ r = 1) :
    adj σ g ^ r = 1 := (traceSplit σ).power g r (conj_power σ g r h)

variable {σ} {ρ : G →* Module.End K V}

def blockMap (a : W →ₗ[K] V) (b : V →ₗ[K] W) :
    Module.End K W →ₗ[K] Module.End K V where
  toFun A := a.comp (A.comp b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def blockSplit (s : Summand σ ρ) : Summand (conjAction σ) (conjAction ρ) where
  i := blockMap s.i s.π
  π := blockMap s.π s.i
  retract A := by
    apply LinearMap.ext
    intro v
    change s.π (s.i (A (s.π (s.i v)))) = A v
    rw [s.retract, s.retract]
  incl g A := by
    apply LinearMap.ext
    intro v
    change s.i (σ g (A (σ g⁻¹ (s.π v)))) = ρ g (s.i (A (s.π (ρ g⁻¹ v))))
    rw [s.incl, s.proj]
  proj g A := by
    apply LinearMap.ext
    intro v
    change s.π (ρ g (A (ρ g⁻¹ (s.i v)))) = σ g (s.π (A (s.i (σ g⁻¹ v))))
    rw [s.proj, s.incl]

/-- The coefficient summand needed by principal_of_local and localKernel_zero.
The projection first undoes the ambient trace pairing, then takes the
constituent's diagonal block and subtracts the scalar trace part. -/
def coefficient [FiniteDimensional K V] (s : Summand σ ρ) :
    Summand (adj σ) (dualAction (conjAction ρ)) :=
  ((traceSplit σ).trans (blockSplit s)).trans (dualSplit ρ)


/-- For a split constituent of a colored representation factoring through the twist
quotient, the given splitting induces the one needed in degree one. -/
theorem vanishing [FiniteDimensional K V] {I : Type*} (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ψ : (G ⧸ N) →* Module.End K V)
    (split : Summand σ (ψ.comp (QuotientGroup.mk' N)))
    (rigid : Rigid (dualAction (conjAction ψ)))
    {J : I → Type*} [∀ i, Group (J i)] (f : ∀ i, J i →* G)
    (sees : Cochain.Sees s f) :
    Cochain.localKernel (adj σ) f = ⊥ := by
  apply Cochain.localKernel_zero _ s r N rels ord _ rigid _ f sees
  have act : (dualAction (conjAction ψ)).comp (QuotientGroup.mk' N) =
      dualAction (conjAction (ψ.comp (QuotientGroup.mk' N))) := by
    apply MonoidHom.ext
    intro g
    ext ℓ A
    change ℓ (ψ ((QuotientGroup.mk' N g)⁻¹) * A * ψ ((QuotientGroup.mk' N g)⁻¹)⁻¹) =
      ℓ (ψ (QuotientGroup.mk' N g⁻¹) * A * ψ (QuotientGroup.mk' N (g⁻¹)⁻¹))
    simp only [map_inv,inv_inv]
  rw [act]
  exact coefficient split

end Adjoint
end LeanK6.PeriodMaps
