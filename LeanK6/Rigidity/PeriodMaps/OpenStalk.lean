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

public import LeanK6.Rigidity.PeriodMaps.ImageComplex

@[expose] public section

/-!
# Local degree-one classes and the image complex

The punctured chart can have nonzero first cohomology. For finite joint monodromy it
is a direct sum of one copy of the simultaneous fixed space per coordinate. The
isomorphism on the cochain quotient gives injectivity of restriction to the coordinate
axes, including ramified axes, and a comparison with the global kernel.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Crossing

open Cochain

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
variable (T : Loops n →* Module.End K V) (r : ℕ) (tors : ∀ i, T (axis i) ^ r = 1)

include tors

theorem action_trivial (i : Fin n) : T (axis i ^ r) = 1 := by rw [map_pow,tors]

theorem power_fixed (b : Z T) (i : Fin n) : b.val (axis i ^ r) ∈ fixed T := by
  apply (fixed_iff T _).mpr
  intro z
  have h := (b.property z (axis i ^ r)).symm.trans
    ((congrArg b.val (mul_comm z (axis i ^ r))).trans (b.property _ _))
  rw [action_trivial T r tors i,one_apply_eq_self, add_comm (b.val (axis i ^ r))] at h
  exact add_left_cancel h

def windingZ : Z T →ₗ[K] (Fin n → fixed T) where
  toFun b := fun i => ⟨_,power_fixed T r tors b i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def winding : H1 T →ₗ[K] (Fin n → fixed T) :=
  (LinearMap.range (diff T)).liftQ (windingZ T r tors) (by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    apply Subtype.ext
    change v - T (axis i ^ r) v = 0
    rw [action_trivial T r tors, one_apply_eq_self, sub_self])

theorem winding_mk (b : Z T) (i : Fin n) :
    (winding T r tors (Submodule.Quotient.mk b) i).val = b.val (axis i ^ r) := rfl

variable [CharZero K] [NeZero r]

theorem winding_inj : Function.Injective (winding T r tors) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := rep T b
  have zero (i : Fin n) : p.b (axis i ^ r) = 0 := congrArg Subtype.val (congrFun hx i)
  have acts (z : Loops n) : z ^ r ∈ p.kernel := by
    have hz : z ∈ Subgroup.closure (Set.range (axis (n:=n))) := by rw [generated];trivial
    induction hz using Subgroup.closure_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact (p.mem_kernel _).mpr ⟨action_trivial T r tors i,zero i⟩
    | one => rw [one_pow]; exact p.kernel.one_mem
    | mul x y _ _ h k => rw [mul_pow]; exact p.kernel.mul_mem h k
    | inv x _ h => rw [inv_pow]; exact p.kernel.inv_mem h
  let H := (residue r (n:=n)).ker
  letI : Finite (Loops n ⧸ H) := Finite.of_injective (deck r) (deck r).injective
  have sub : H ≤ p.kernel := by
    unfold H
    rw [ramified_kernel]
    rintro _ ⟨z,rfl⟩
    exact acts z
  apply (class_zero p).mpr
  apply p.finite_index H
  apply (p.pull H.subtype).principal_iff.mpr
  exact ⟨0,fun g => sub g.property 0⟩

theorem winding_surj : Function.Surjective (winding T r tors) := by
  intro v
  let b : Z T := ⟨fun z => (r : K)⁻¹ • ∑ i, (z i).toAdd • (v i).val,by
    intro x y
    simp only [Pi.mul_apply,toAdd_mul,add_smul,Finset.sum_add_distrib,smul_add,map_smul,
      map_sum,map_zsmul]
    have fix (i : Fin n) : T x (v i).val = (v i).val := (fixed_iff T _).mp (v i).property x
    simp only [fix]⟩
  refine ⟨Submodule.Quotient.mk b,?_⟩
  funext i
  apply Subtype.ext
  rw [winding_mk]
  change (r : K)⁻¹ • ∑ j, ((axis i ^ r) j).toAdd • (v j).val = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.pow_apply,axis,Pi.mulSingle_eq_same,toAdd_pow]
    change (r : K)⁻¹ • (r • (1:ℤ)) • (v i).val = (v i).val
    rw [nsmul_eq_mul,mul_one,natCast_zsmul,← Nat.cast_smul_eq_nsmul K]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne r)) _
  · intro j _ h
    rw [Pi.pow_apply,axis,Pi.mulSingle_eq_of_ne h,one_pow,toAdd_one,zero_smul]
  · simp

def openH1 : H1 T ≃ₗ[K] (Fin n → fixed T) :=
  LinearEquiv.ofBijective _ ⟨winding_inj T r tors, winding_surj T r tors⟩

/-- At a crossing, a single cohomological degree in the *open* local
model is the product of n copies of the degree-zero image complex. -/
def openVsImage : H1 T ≃ₗ[K] (Fin n → ImageComplex.H0 T (ImageComplex.localAxes n)) :=
  (openH1 T r tors).trans (LinearEquiv.piCongrRight (fun _ =>
    (ImageComplex.evaluate T _ (generated n) r (NeZero.ne r)
      (fun z => by rw [← map_pow]; exact trivial_cover r T tors z)).symm))

omit tors in
theorem principal_on_axes (p : Period K (Loops n) V)
    (hr : ∀ i, p.T (axis i) ^ r = 1) :
    p.Principal ↔ LocalZero p (Set.range axis) := by
  constructor
  · rintro ⟨v,hv⟩ t _
    refine ⟨1,one_ne_zero,-v,?_⟩
    rw [hv,map_neg]
    abel
  · intro h
    apply (class_zero p).mp
    apply winding_inj p.T r hr
    rw [map_zero]
    funext i
    apply Subtype.ext
    obtain ⟨l,hl,w⟩ := h _ (Set.mem_range_self i)
    exact p.ramified_twist (axis i) r l hl (action_trivial p.T r hr i) w


omit tors
variable {Γ I : Type*} [Group Γ]

/-- Each coordinate is tested on its own cyclic subgroup. -/
def axes (d : I → ℕ) (f : ∀ i, Loops (d i) →* Γ)
    (a : Σ i, Fin (d i)) : Multiplicative ℤ →* Γ :=
  (f a.1).comp (zpowersHom _ (axis a.2))

theorem only_axes (ρ : Γ →* Module.End K V) (d : I → ℕ)
    (f : ∀ i, Loops (d i) →* Γ)
    (ord : ∀ i, ∃ m : ℕ, m ≠ 0 ∧ ∀ j, ρ (f i (axis j)) ^ m = 1) :
    localKernel ρ f = localKernel ρ (axes d f) := by
  apply Submodule.ext
  intro x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := rep ρ b
  change cls p ∈ localKernel p.T f ↔ cls p ∈ localKernel p.T (axes d f)
  rw [in_localKernel,in_localKernel]
  constructor
  · intro h a
    exact (p.pull (f a.1)).principal_pull (zpowersHom _ (axis a.2)) (h a.1)
  · intro h i
    obtain ⟨m,hm,ho⟩ := ord i
    letI : NeZero m := ⟨hm⟩
    apply (principal_on_axes m _ ho).mpr
    rintro t ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := h ⟨i,j⟩
    refine ⟨1,one_ne_zero,-w,?_⟩
    have z := hw (Multiplicative.ofAdd 1)
    change p.b (f i (axis j ^ (1:ℤ))) = w - p.T (f i (axis j ^ (1:ℤ))) w at z
    rw [zpow_one] at z
    rw [pow_one,map_neg]
    change p.b (f i (axis j)) = -p.T (f i (axis j)) w - -w
    rw [z]; abel

/-- Combine the coefficient retraction with the local calculation. The condition `Sees`
allows products of meridians at a single crossing. Vanishing of the class can be
checked one meridian at a time. -/
theorem meridians_zero {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W]
    [FiniteDimensional K W] [FiniteDimensional K V] {σ : Γ →* Module.End K W}
    (s : Set Γ) (k : ℕ) (N : Subgroup Γ) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ k) '' s))
    (ord : ∀ t ∈ s, t ^ k ∈ N)
    (ψ : (Γ ⧸ N) →* Module.End K V)
    (split : Summand σ (ψ.comp (QuotientGroup.mk' N)))
    (rigid : Rigid (Adjoint.dualAction (Adjoint.conjAction ψ)))
    (d : I → ℕ) (f : ∀ i, Loops (d i) →* Γ)
    (lift : ∀ i j, Lift (ψ.comp (QuotientGroup.mk' N)) (f i (axis j)))
    (sees : Sees s f) :
    localKernel (Adjoint.adj σ) (axes d f) = ⊥ := by
  have power (i : I) : ∃ m : ℕ, m ≠ 0 ∧ ∀ j, Adjoint.adj σ (f i (axis j)) ^ m = 1 := by
    obtain ⟨m,hm,h⟩ := uniform_order _ (f i) (lift i)
    exact ⟨m,hm,fun j => Adjoint.adj_power σ _ m (split.power _ _ (h j))⟩
  rw [← only_axes _ d f power]
  exact Adjoint.vanishing s k N rels ord ψ split rigid f sees

end LeanK6.PeriodMaps.Crossing
