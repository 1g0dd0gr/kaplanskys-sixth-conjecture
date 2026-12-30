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

public import LeanK6.Rigidity.PeriodMaps.Adjoint

@[expose] public section

/-!
# Local monodromy and the coordinatewise finite root cover

For a punctured polydisc with a normal crossing, the positive coordinate
meridians generate the free abelian loop group. The r-th power map is
injective. Its cokernel is a product of groups of r-th roots of unity.
A constituent and its trace-zero adjoint descend to this product under the
following hypotheses. The local group maps to the global one, its image
after ramification lifts to the closure of finitely many disjoint twists
and rotations, and those generators satisfy the prescribed torsion relations.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Crossing

open Four

abbrev Loops (n : ℕ) := Fin n → Multiplicative ℤ

variable {n : ℕ}

def axis (i : Fin n) : Loops n := Pi.mulSingle i (Multiplicative.ofAdd 1)

theorem generated (n : ℕ) :
    Subgroup.closure (Set.range (axis (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have decomp : (∏ i : Fin n, axis i ^ (z i).toAdd) = z := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · rw [Pi.pow_apply, axis, Pi.mulSingle_eq_same, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      rfl
    · intro i _ h
      rw [Pi.pow_apply, axis, Pi.mulSingle_eq_of_ne (Ne.symm h), one_zpow]
    · simp
  rw [← decomp]
  apply Subgroup.prod_mem
  exact fun i _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

variable (r : ℕ)

def residue : Loops n →* Frames r n where
  toFun z := fun i => Multiplicative.ofAdd ((z i).toAdd : ZMod r)
  map_one' := by funext i; simp
  map_mul' x y := by funext i; simp

theorem residue_axis (i : Fin n) : residue r (axis i) = turn r i := by
  funext j
  change Multiplicative.ofAdd (((axis i j).toAdd : ℤ) : ZMod r) = turn r i j
  by_cases h : j = i
  · subst j
    simp [axis,turn]
  · simp [axis,turn,h]

theorem power_injective [NeZero r] :
    Function.Injective (powMonoidHom r : Loops n →* Loops n) := by
  intro x y h
  funext i
  apply Multiplicative.toAdd.injective
  have hi : ((x^r) i).toAdd = ((y^r) i).toAdd :=
    congrArg Multiplicative.toAdd (congrFun h i)
  rw [Pi.pow_apply,Pi.pow_apply,toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne r)) hi

theorem ramified_kernel :
    (residue r (n := n)).ker = (powMonoidHom r : Loops n →* Loops n).range := by
  apply Subgroup.ext
  intro z
  constructor
  · intro h
    have hi (i : Fin n) : (r : ℤ) ∣ (z i).toAdd := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
      exact congrArg Multiplicative.toAdd (congrFun (MonoidHom.mem_ker.mp h) i)
    choose y hy using hi
    refine ⟨fun i => Multiplicative.ofAdd (y i),?_⟩
    funext i
    apply Multiplicative.toAdd.injective
    change (((fun i => Multiplicative.ofAdd (y i)) ^ r) i).toAdd = (z i).toAdd
    rw [Pi.pow_apply, toAdd_pow, nsmul_eq_mul, hy]
    rfl
  · rintro ⟨y,rfl⟩
    change residue r (y ^ r) = 1
    rw [map_pow, frame_power]

variable [NeZero r]

def chooseLift (x : Frames r n) : Loops n := fun i =>
  Multiplicative.ofAdd ((x i).toAdd.val : ℤ)

theorem lifts : Function.RightInverse (chooseLift r) (residue r (n := n)) := by
  intro x
  funext i
  apply Multiplicative.toAdd.injective
  change (((x i).toAdd.val : ℤ) : ZMod r) = (x i).toAdd
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

def deck : ((Loops n) ⧸ (residue r).ker) ≃* Frames r n :=
  QuotientGroup.quotientKerEquivOfSurjective _ (lifts r).surjective

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

omit [NeZero r] in
/-- Triviality on the coordinate powers implies triviality on the covering group. -/
theorem trivial_cover (ρ : Loops n →* Module.End K V)
    (h : ∀ i, ρ (axis i) ^ r = 1) (z : Loops n) : ρ (z ^ r) = 1 := by
  have hz : z ∈ Subgroup.closure (Set.range axis) := by rw [generated]; trivial
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [map_pow, h]
  | one => simp
  | mul x y _ _ ih jh => rw [mul_pow, map_mul, ih, jh, one_mul]
  | inv x _ ih =>
    rw [inv_pow]
    calc
      _ = ρ (x^r) * ρ (x^r)⁻¹ := by rw [ih,one_mul]
      _ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]

def factored (ρ : Loops n →* Module.End K V) (h : ∀ i, ρ (axis i) ^ r = 1) :
    Frames r n →* Module.End K V := by
  have ker : (residue r).ker ≤ ρ.toHomUnits.ker := by
    rw [ramified_kernel]
    rintro x ⟨y,rfl⟩
    exact Units.ext (trivial_cover r ρ h y)
  exact (Units.coeHom _).comp ((residue r).liftOfRightInverse
    (chooseLift r) (lifts r) ⟨ρ.toHomUnits,ker⟩)

theorem factor_apply (ρ : Loops n →* Module.End K V) (h : ∀ i, ρ (axis i) ^ r = 1)
    (z : Loops n) : factored r ρ h (residue r z) = ρ z := by
  unfold factored
  rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem finite_image (ρ : Loops n →* Module.End K V) (h : ∀ i, ρ (axis i) ^ r = 1) :
    (Set.range ρ).Finite := by
  apply (Set.finite_range (factored r ρ h)).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨_,factor_apply r ρ h z⟩

/-- A geometric lift into a subgroup of G. The generators themselves
need not have finite order in G: it is their images that are torsion. -/
def Lift (ρ : G →* Module.End K V) (g : G) : Prop :=
  ∃ (s : Set G) (m : ℕ), s.Finite ∧ m ≠ 0 ∧
    (∀ a ∈ s, ∀ b ∈ s, a*b = b*a) ∧ (∀ a ∈ s, IsOfFinOrder (ρ a)) ∧
    g ^ m ∈ Subgroup.closure s

theorem torsion_of_lift (ρ : G →* Module.End K V) (g : G) (h : Lift ρ g) :
    IsOfFinOrder (ρ g) := by
  obtain ⟨s,m,fin,hm,comm,tors,mem⟩ := h
  let R := ρ.toHomUnits
  have hc : ∀ a ∈ R '' s, ∀ b ∈ R '' s, a*b = b*a := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [← map_mul, ← map_mul, comm a ha b hb]
  have ht : ∀ a ∈ R '' s, IsOfFinOrder a := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨d,hd,p⟩ := isOfFinOrder_iff_pow_eq_one.mp (tors a ha)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,Units.ext p⟩
  have hmem : R g ^ m ∈ Subgroup.closure (R '' s) := by
    rw [← map_pow]
    have le : Subgroup.closure s ≤ (Subgroup.closure (R '' s)).comap R := by
      apply (Subgroup.closure_le _).mpr
      exact fun a ha => Subgroup.subset_closure (Set.mem_image_of_mem _ ha)
    exact le mem
  obtain ⟨d,hd,p⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (finite_local_lift _ (fin.image R) hc ht (R g) m hm hmem)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,congrArg Units.val p⟩


theorem uniform_order (ρ : G →* Module.End K V) (f : Loops n →* G)
    (h : ∀ i, Lift ρ (f (axis i))) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ i, ρ (f (axis i)) ^ m = 1 := by
  let m := ∏ i, orderOf (ρ (f (axis i)))
  refine ⟨m,Finset.prod_ne_zero_iff.mpr ?_,?_⟩
  · exact fun i _ => (torsion_of_lift _ _ (h i)).orderOf_pos.ne'
  · intro i
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- The same ramification degree suffices for W and End₀(W), with the latter action
induced by conjugation. -/
theorem common_cover [CharZero K] [FiniteDimensional K W] [Nontrivial W]
    {σ : G →* Module.End K W} {ρ : G →* Module.End K V}
    (s : Summand σ ρ) (f : Loops n →* G) (h : ∀ i, Lift ρ (f (axis i))) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ τ : Frames m n →* Module.End K W,
      (∀ z, τ (residue m z) = σ (f z)) ∧
      (∀ z, Adjoint.adj τ (residue m z) = Adjoint.adj σ (f z)) ∧
      (∀ z, σ (f (z ^ m)) = 1 ∧ Adjoint.adj σ (f (z ^ m)) = 1) ∧
      (Set.range (σ.comp f)).Finite ∧ (Set.range ((Adjoint.adj σ).comp f)).Finite := by
  obtain ⟨m,hm,p⟩ := uniform_order ρ f h
  letI : NeZero m := ⟨hm⟩
  have t : ∀ i, σ (f (axis i)) ^ m = 1 := fun i => s.power _ _ (p i)
  have u : ∀ i, Adjoint.adj σ (f (axis i)) ^ m = 1 :=
    fun i => Adjoint.adj_power σ _ _ (t i)
  let τ := factored m (σ.comp f) t
  have a : ∀ z, τ (residue m z) = σ (f z) := factor_apply m (σ.comp f) t
  refine ⟨m,hm,τ,a,?_,?_,finite_image m (σ.comp f) t,
    finite_image m ((Adjoint.adj σ).comp f) u⟩
  · intro z
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change τ (residue m z) * A.val * τ (residue m z)⁻¹ =
      σ (f z) * A.val * σ (f z)⁻¹
    rw [a, ← map_inv, a, map_inv]
  · intro z
    exact ⟨trivial_cover m (σ.comp f) t z, trivial_cover m ((Adjoint.adj σ).comp f) u z⟩

/-- Sections invariant on a connected covering component. -/
def fixed (ρ : G →* Module.End K V) : Submodule K V :=
  ⨅ g, LinearMap.ker (ρ g - 1)

theorem fixed_iff (ρ : G →* Module.End K V) (x : V) :
    x ∈ fixed ρ ↔ ∀ g, ρ g x = x := by
  simp only [fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero]

theorem fixed_generators (ρ : G →* Module.End K V) {I : Type*} (s : I → G)
    (gen : Subgroup.closure (Set.range s) = ⊤) :
    fixed ρ = ⨅ i, LinearMap.ker (ρ (s i) - 1) := by
  apply Submodule.ext
  intro x
  simp only [fixed_iff, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero]
  refine ⟨fun h i => h (s i), ?_⟩
  intro hi g
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [gen];trivial
  induction hg using Subgroup.closure_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hi i
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul,mul_apply_eq_comp,hb,ha]
  | inv a _ ha =>
    calc
      _ = ρ a⁻¹ (ρ a x) := by rw [ha]
      _ = x := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,map_one,
        one_apply_eq_self]

/-- The stalk H⁰ is the simultaneous fixed space, computed on either
the infinite local fundamental group or the finite deck group. -/
theorem descent_fixed (ρ : Loops n →* Module.End K V) (h : ∀ i, ρ (axis i) ^ r = 1) :
    fixed (factored r ρ h) = fixed ρ := by
  rw [fixed_generators _ _ (turns_generate r n),fixed_generators ρ _ (generated n)]
  simp only [← residue_axis, factor_apply]

end LeanK6.PeriodMaps.Crossing
