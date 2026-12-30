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

public import LeanK6.Rigidity.PeriodMaps.Four
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Local node and branch-rotation groups (§§4.2, 4.5)

The action on the smoothing parameter is the product of the branch
characters. Its kernel is the antidiagonal. The calculation with roots
of unity over the scalar field gives the group quotient and characterizes
the periods that descend to it.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Node

open Polynomial

variable {K : Type*} [Field K]

/-- Over an algebraically closed field of characteristic zero the turn group for four
marked points is isomorphic to μᵣ. -/
def rootEquiv (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (r : ℕ) [NeZero r] : Four.Root r ≃* rootsOfUnity r K := by
  let p : K[X] := X ^ r - C 1
  have sep : p.Separable :=
    separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (NeZero.ne r)) one_ne_zero
  have nz : p ≠ 0 := X_pow_sub_C_ne_zero (NeZero.pos r) _
  let e : rootsOfUnity r K ≃ p.rootSet K :=
    (rootsOfUnityEquivNthRoots K r).trans (Equiv.subtypeEquivRight (fun x => by
      rw [mem_nthRoots (NeZero.pos r), mem_rootSet_of_ne nz]
      simp [p, sub_eq_zero]))
  apply mulEquivOfCyclicCardEq
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)]
  simp only [Four.Root, Fintype.card_multiplicative, ZMod.card, p, natDegree_X_pow_sub_C]

variable (R : Type*) [CommGroup R]

/-- The change of the node coordinate in the product of two root charts. -/
def smoothing : (R × R) →* R where
  toFun t := t.1 * t.2
  map_one' := one_mul _
  map_mul' _ _ := mul_mul_mul_comm _ _ _ _

/-- The kernel direction of the map (u,v) ↦ uv. -/
def anti : R →* (R × R) where
  toFun t := (t,t⁻¹)
  map_one' := by simp
  map_mul' x y := by simp [mul_comm x⁻¹ y⁻¹]

theorem smoothing_onto : Function.Surjective (smoothing R) :=
  fun z => ⟨(z,1), mul_one z⟩

theorem smoothing_kernel : (smoothing R).ker = (anti R).range := by
  apply Subgroup.ext
  rintro ⟨x,y⟩
  constructor
  · intro h
    change x*y = 1 at h
    refine ⟨x,?_⟩
    change (x,x⁻¹) = (x,y)
    rw [eq_inv_of_mul_eq_one_right h]
  · rintro ⟨z,h⟩
    rw [← h]
    exact mul_inv_cancel z

def smoothed : ((R × R) ⧸ (smoothing R).ker) ≃* R :=
  QuotientGroup.quotientKerEquivOfSurjective _ (smoothing_onto R)

/-- For every fixed smoothing root, choosing the first branch root
determines the second uniquely. -/
def fiber (z : R) : R ≃ {x : R × R // smoothing R x = z} where
  toFun x := ⟨(x,x⁻¹*z),mul_inv_cancel_left x z⟩
  invFun t := t.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    change (x,x⁻¹*z) = (x,y)
    change x*y = z at h
    rw [← h, inv_mul_cancel_left]

variable {R} {A B E : Type*} [Group A] [Group B] [AddCommGroup E] [Module K E]

/-- The two central homomorphisms are the rotations at the two branches.
They need not be injective on fundamental groups. -/
structure Branches (R A B : Type*) [CommGroup R] [Group A] [Group B] where
  a : R →* A
  b : R →* B
  left : ∀ t, a t ∈ Subgroup.center A
  right : ∀ t, b t ∈ Subgroup.center B

namespace Branches
variable (e : Branches R A B)

def relation : R →* (A × B) := (e.a.prodMap e.b).comp (anti R)

theorem central (x : A × B) (h : x ∈ e.relation.range) :
    x ∈ Subgroup.center (A × B) := by
  obtain ⟨t,rfl⟩ := h
  rw [Subgroup.mem_center_iff]
  rintro ⟨g,h⟩
  exact Prod.ext (Subgroup.mem_center_iff.mp (e.left t) g)
    (Subgroup.mem_center_iff.mp (e.right t⁻¹) h)

instance : (e.relation.range).Normal where
  conj_mem := by
    intro x hx g
    rw [Subgroup.mem_center_iff.mp (e.central x hx) g, mul_inv_cancel_right]
    exact hx

abbrev Glued := (A × B) ⧸ e.relation.range

def clutch : (A × B) →* e.Glued := QuotientGroup.mk' _

theorem clutch_onto : Function.Surjective e.clutch := QuotientGroup.mk'_surjective _

theorem clutch_kernel : e.clutch.ker = e.relation.range := by
  apply Subgroup.ext
  intro x
  exact QuotientGroup.eq_one_iff x

theorem finite_kernel [Finite R] : Finite e.clutch.ker := by
  rw [e.clutch_kernel]
  exact Finite.of_surjective _ e.relation.rangeRestrict_surjective

theorem equal_rotations (t : R) : e.clutch (e.a t,1) = e.clutch (1,e.b t) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply MonoidHom.mem_ker.mp
  rw [e.clutch_kernel]
  exact ⟨t,by simp [relation, anti]⟩

/-- A representation of the product descends when the two branch rotations have the same
action. -/
theorem descend {M : Type*} [Monoid M] (F : A × B →* M)
    (balance : ∀ t, F (e.a t,1) = F (1,e.b t)) :
    ∃! L : e.Glued →* M, ∀ x, L (e.clutch x) = F x := by
  have h : e.relation.range ≤ F.ker := by
    rintro x ⟨t,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change F (e.a t,e.b t⁻¹) = 1
    rw [show (e.a t,e.b t⁻¹) = (e.a t,1) * (1,e.b t⁻¹) by simp,
      map_mul, balance, ← map_mul]
    simp
    exact map_one F
  refine ⟨QuotientGroup.lift _ F h,fun x => QuotientGroup.lift_mk _ h x,?_⟩
  intro L hh
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := e.clutch_onto z
  exact hh x

/-- For every crossed homomorphism with balanced linear action the
translations on the whole relation subgroup vanish automatically. -/
theorem descend_period [CharZero K] [Finite R] (p : Period K (A × B) E)
    (balance : ∀ t, p.T (e.a t,1) = p.T (1,e.b t)) :
    ∃ q : Period K e.Glued E, (∀ x, q.T (e.clutch x) = p.T x) ∧
        (∀ x, q.b (e.clutch x) = p.b x) ∧ (q.Principal ↔ p.Principal) := by
  obtain ⟨L,hL,_⟩ := e.descend p.T balance
  have h : e.relation.range ≤ p.kernel := by
    intro x hx
    have ht : p.T x = 1 := by
      rw [← hL, MonoidHom.mem_ker.mp (show x ∈ e.clutch.ker by rw [e.clutch_kernel]; exact hx),
        map_one]
    refine (p.mem_kernel _).mpr ⟨ht,?_⟩
    obtain ⟨t,rfl⟩ := hx
    have hv := p.multiple _ ht (Nat.card R)
    rw [← map_pow, pow_card_eq_one', map_one, p.b_one, ← Nat.cast_smul_eq_nsmul K] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨q,hT,hb⟩ := p.quotient e.relation.range h
  refine ⟨q,hT,hb,?_⟩
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,fun x => by rw [← hb, hz, hT]⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.clutch_onto y
    exact (hb x).trans ((hz x).trans (by rw [← hT]; rfl))

/-- The rigid product calculation for the central quotient. -/
theorem principal_of_slices (q : Period K e.Glued E)
    (semi : ((q.pull e.clutch).pull (MonoidHom.inr A B)).SplitAction)
    (left : ((q.pull e.clutch).pull (MonoidHom.inl A B)).Principal)
    (right : ((q.pull e.clutch).pull (MonoidHom.inr A B)).Principal) :
    q.Principal := by
  apply q.principal_of_surjective e.clutch e.clutch_onto
  obtain ⟨π⟩ := Period.split_invariants _ semi
  obtain ⟨x,hx⟩ := (Period.principal_iff _).mp left
  obtain ⟨y,hy⟩ := (Period.principal_iff _).mp right
  exact (Period.principal_iff _).mpr ⟨_,Period.product_fixed _ π x y hx hy⟩

end Branches

/-- Algebraic local chart of a trivalent/trivalent boundary component,
with two original markings retained on each side and the last root on
each side glued into one smoothing root. -/
abbrev Three (R : Type*) := R × R × R

abbrev Edge (R : Type*) := (R × R) × (R × R) × R

def node_inclusion (R : Type*) [CommGroup R] : R →* Three R where
  toFun x := (1,1,x)
  map_one' := rfl
  map_mul' _ _ := by simp

def pair (R : Type*) [CommGroup R] : Branches R (Three R) (Three R) where
  a := node_inclusion R
  b := node_inclusion R
  left := fun _ => Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)
  right := fun _ => Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)

def join (R : Type*) [CommGroup R] : Three R × Three R →* Edge R where
  toFun x := ((x.1.1,x.1.2.1),(x.2.1,x.2.2.1),x.1.2.2 * x.2.2.2)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]
    rw [mul_mul_mul_comm x.1.2.2]

theorem join_onto (R : Type*) [CommGroup R] : Function.Surjective (join R) := by
  rintro ⟨⟨w,x⟩,⟨y,z⟩,t⟩
  exact ⟨((w,x,t),(y,z,1)), by simp [join]⟩

theorem join_kernel (R : Type*) [CommGroup R] :
    (join R).ker = (pair R).relation.range := by
  apply Subgroup.ext
  rintro ⟨⟨w,x,t⟩,⟨y,z,s⟩⟩
  constructor
  · intro h
    change ((w,x),(y,z),t*s) = ((1,1),(1,1),1) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩ := h
    exact ⟨t,by rw [eq_inv_of_mul_eq_one_right h]; rfl⟩
  · rintro ⟨a,h⟩
    rw [← h]
    apply MonoidHom.mem_ker.mpr
    change ((1,1),(1,1),a*a⁻¹) = (1 : Edge R)
    rw [mul_inv_cancel]
    rfl

/-- In this local model no further relations among the four surviving
rotations or the smoothing rotation occur. -/
def edgeEquiv (R : Type*) [CommGroup R] : (pair R).Glued ≃* Edge R :=
  (QuotientGroup.quotientMulEquivOfEq (join_kernel R).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (join R) (join_onto R))

end LeanK6.PeriodMaps.Node
